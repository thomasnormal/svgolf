// Derived from play/gemm/n3: treeg10 with mixed majority at CSA node 6.
// play/gemm/n3 (f5a541e stores & packed-struct interface):
// - 3-stage Pogue-Nicolici travelling-sums 3-thirds shared-XOR vector Wallace carry-save cell (297 flops/cell)
// - 4-bank 5-limb redundant-carry row accumulator (CHUNK = 8*E = 1024 vectors -> halves weight memory traffic)
// - 15-stage vector Wallace output stage + 3-stage 4x4 CS edge corrections + 2-stage CSel edge differencer
// - Direct activation-store reads and write-only result-store writes (zero xbuf SRAM, zero output FIFO)
// - Factored LAT-paced zero-wait per-tile weight loader (gemm_wload, hold <= 1) and boundary-registered broadcasts
// Zero third-party RTL: every module is original code built on play/gemm/n2.

module gemm #(parameter int LGE = 2, parameter int LAT = 3) (
  input  logic                   clk, rst,
  input  logic                   job_valid,
  input  gemm_pkg::job_t         job,
  output logic                   job_ready,
  output logic                   job_done,
  output logic                   rq_valid,
  output gemm_pkg::burst_t       rq,
  input  logic                   rq_ready,
  input  logic                   rd_valid,
  input  logic [16*(1<<LGE)-1:0] rd_data,
  output logic                   rd_ready,
  output logic                   x_rd,
  output gemm_pkg::seg_t         x_addr,
  input  logic [16*(1<<LGE)-1:0] x_data,
  output logic                   y_wr,
  output gemm_pkg::seg_t         y_addr,
  output logic [16*(1<<LGE)-1:0] y_data
);
  localparam int E        = 1 << LGE;
  localparam int H        = E / 2;
  localparam int MEMW     = 16 * E;
  localparam int DWW      = 34 * H;                    // 17b + 17b travelling-sum weight differences per col
  localparam int SW       = 32 + LGE;
  localparam int CHUNK    = 8 * E;                     // 4 SRAM banks/row -> 1024 vectors/chunk at E=128
  localparam int VW       = LGE + 3;
  localparam int VLO      = (VW > 5) ? 5 : 3;
  localparam int NS_R     = (E > 8) ? (E / 8) : 1;
  localparam int NS_C     = (H > 8) ? (H / 8) : 1;
  localparam int WCORR_L  = LGE + 10;                  // 3s mul16_b + (LGE-1)s cstree + 8s cpa39
  localparam int T_MEET   = (H + 6 > 17) ? (H + 6) : 17;
  localparam int S_PAD    = T_MEET - (H + 6);
  localparam int CX_PAD   = T_MEET - (LGE + 13);       // x0(+2) + 4s xpair + (LGE-1)s cstree + 8s cpa39
  localparam int DL       = T_MEET + 9;                // from x_rd to row 0's SRAM accumulate read (8s ipcpa)
  localparam int DRAIN    = DL + E + 1;                // from last x_rd to M_RO (+3 for 5-cyc 2-stage SRAM write)
  localparam int SCALE_L  = 31;                        // 4s head + 3s booth mul + 10s cpa + 8s tail -> < 265 ps
  localparam int TPIPE    = SCALE_L + 3;               // +2 r_rd/r_v tree +1 SRAM +18 scale = 21
  localparam int G_RST    = NS_R + 2;                  // NS_R array stacks + 1 ldgen/ldd + 1 trees

  // ---- job & chunk registers
  logic [3:0]      lgn_q;
  logic [4:0]      nbm;
  logic [15:0]     rem;
  logic [15-VW:0]  vbase_hi;
  logic [VW-1:0]   cnt_m2, rem_lo_m2;
  logic            cnt_is1, cnt_is2;
  logic            cnt_m4;
  logic            rem_gt_q, rem_is0, rem_eq1_q, rem_eq2_q;
  logic [9:0]      m_tiles_m1;

  // ---- one-hot main FSM (no M_INGEST, no output backpressure!)
  logic            st_idle, st_tile_init, st_tile, st_run, st_drain, st_ro, st_flush;
  logic            tile_will_leave;
  logic [2:0]      rst_hold;
  logic [4:0]      rr, cc, rr_p1, cc_p1;
  logic            cc_is_nbm, rr_is_nbm;
  logic [15-VW:0]  vbase_p1, rem_hi_m1_q;

  logic            init_p1, init_p2, flush_upd, flush_p1, flush_p2, flush_armed;

  // ---- child control registers
  logic                     swap, x_rd_d1, x_rd_d2, x_rd_d3, go_ok, r_rd, chunk_req;
  logic [VW-1:0]            r_v;
  logic [20:0]              r_tag;

  // ---- inter-module wires (every broadcast registered at module boundaries)
  logic [15:0]                   mul, zp, lo, hi;
  logic [5:0]                    shift;
  logic                          t_y_wr, t_empty;
  logic [20:0]                   tag_out;
  logic                          sh_full, b_is0;
  logic [G_RST-1:0]              rst_t;
  logic [NS_R-1:0]               r_rd_t;
  logic [NS_R*VW-1:0]            r_v_t;
  logic [2*(NS_C + 1)-1:0]       rd_ctrl_t;
  logic [NS_C-1:0]               swap_t;
  logic [MEMW-1:0]               wbeat0;
  logic [DWW-1:0]                dwbeat_cs;
  logic [E-1:0]                  ld0;
  logic [H-1:0]                  sk_swap;
  logic [SW-1:0]                 sk_cx, cw_d0;
  logic [MEMW-1:0]               ya;
  logic [16*H-1:0]               sk_xlo;
  logic [16*H-1:0]               sk_xhi;

  logic start_pass, flush_done;
  assign start_pass = st_tile & sh_full & go_ok;
  assign flush_done = flush_armed & t_empty;

  // Factored leaf modules (keep LAT, static job regs, and tag pipeline off top-level gemm timing)
  gemm_wload #(.LGE(LGE), .LAT(LAT)) u_wload (
    .clk(clk), .rst(rst), .rq_ready(rq_ready), .rd_valid(rd_valid),
    .chunk_req(chunk_req), .tiles_ld(init_p2), .st_tile(st_tile), .go_ok(go_ok),
    .m_tiles_m1(m_tiles_m1), .rq_valid(rq_valid), .rq(rq),
    .rd_ready(rd_ready), .sh_full(sh_full), .b_is0(b_is0));
  gemm_jobreg u_jobreg (
    .clk(clk), .job_valid(job_valid), .job_ready(job_ready), .job(job),
    .mul(mul), .shift(shift), .zp(zp), .lo(lo), .hi(hi));
  gemm_tpipe #(.TPIPE(TPIPE)) u_tpipe (
    .clk(clk), .rst(rst), .r_rd(r_rd), .r_tag(r_tag), .y_wr(t_y_wr), .t_empty(t_empty), .tag_out(tag_out));
  logic [VW-1:0] rv, actl_v;
  logic          rv_last, dcnt_z, actl_rd, actl_first;
  logic [15:0]   x_addr_vec;
  logic [4:0]    x_addr_seg;
  assign x_addr.vec = x_addr_vec;
  assign x_addr.seg = x_addr_seg;
  gemm_rv_dcnt #(.VW(VW), .DRAIN(DRAIN)) u_rvd (
    .clk(clk), .st_tile(st_tile), .st_drain(st_drain), .cnt_is1(cnt_is1), .cnt_is2(cnt_is2),
    .cnt_m2(cnt_m2), .vbase_hi(vbase_hi), .rv(rv), .rv_last(rv_last), .dcnt_z(dcnt_z), .x_addr_vec(x_addr_vec));
  gemm_actl #(.DL(DL), .VW(VW)) u_actl (
    .clk(clk), .x_rd(x_rd), .x_seg(x_addr_seg), .x_vec_lo(x_addr_vec[VW-1:0]),
    .a_rd(actl_rd), .a_first(actl_first), .a_v(actl_v));

  // Broadcast trees and datapath children
  gemm_rst_tree #(.G(G_RST)) u_rst_t (.clk(clk), .rst(rst), .rst_o(rst_t));
  gemm_bcast2 #(.W(1),  .G(NS_R), .RST_EN(1)) u_rrd_t (
    .clk(clk), .rst(rst_t[G_RST-1]), .in(r_rd), .out(r_rd_t));
  gemm_bcast2 #(.W(VW), .G(NS_R), .RST_EN(0)) u_rv_t (
    .clk(clk), .rst(1'b0), .in(r_v), .out(r_v_t));
  gemm_swap_bcast #(.G(NS_C)) u_swap_t (
    .clk(clk), .rst(rst_t[G_RST-1]), .in(swap), .out(swap_t));
  gemm_rd_bcast #(.G(NS_C + 1)) u_rd_t (
    .clk(clk), .rst(rst_t[G_RST-1]), .rd_v(rd_valid), .rd_r(rd_ready), .b0(b_is0), .out(rd_ctrl_t));
  gemm_wreg #(.LGE(LGE), .NS_C(NS_C)) wreg (
    .clk(clk), .rd_ctrl(rd_ctrl_t[2*NS_C-1:0]), .rd_d(rd_data), .wbeat0(wbeat0), .dwbeat_cs(dwbeat_cs));
  gemm_ldgen #(.LGE(LGE)) ldgen_u (
    .clk(clk), .rst(rst_t[G_RST-2]),
    .rd_t(rd_ctrl_t[2*NS_C + 1]), .beat0(rd_ctrl_t[2*NS_C]), .ld(ld0));
  gemm_skewp #(.LGE(LGE), .NS_C(NS_C), .CX_PAD(CX_PAD)) skew (
    .clk(clk), .swap_t(swap_t), .x_in(x_data), .swap_o(sk_swap), .xlo_o(sk_xlo), .xhi_o(sk_xhi), .cx(sk_cx));
  gemm_wcorr #(.LGE(LGE)) wcorr (.clk(clk), .w(wbeat0), .ncw(cw_d0));
  gemm_arrayf #(.LGE(LGE), .NS_R(NS_R), .NS_C(NS_C), .WCORR_L(WCORR_L), .S_PAD(S_PAD)) array (
    .clk(clk), .rst_t(rst_t[NS_R-1:0]), .ld0(ld0), .dw_d0(dwbeat_cs), .cw_d0(cw_d0),
    .swap(sk_swap), .xlo(sk_xlo), .xhi(sk_xhi), .cx(sk_cx),
    .a_rd(actl_rd), .a_first(actl_first), .a_v(actl_v),
    .r_rd_t(r_rd_t), .r_v_t(r_v_t), .mul(mul), .shift(shift), .zp(zp), .lo(lo), .hi(hi), .y(ya));

  // Direct registered writes to the write-only result store (never refused -> zero output FIFO/skid!)
  assign y_wr   = t_y_wr;
  assign y_addr = tag_out;
  assign y_data = ya;

  logic [2:0]     j_lgq;
  logic           rem_gt_chunk;
  logic [VW-1:0]  rem_sub2;

  logic [15-VW:0] vbase_inc, rem_hi_dec;
  logic [4:0]     j_nbm;
  logic [9:0]     j_mtiles_m1;
  assign j_lgq        = 3'(lgn_q - 4'(LGE));
  assign rem_gt_chunk = (|rem[15:VW+1]) | (rem[VW] & (|rem[VW-1:0]));
  // 3+4+3 CSel incrementer/decrementer for rv and dcnt (< 220 ps)

  wire rem_b = (rem[VLO-1:0] < VLO'(2));
  wire [VW-VLO-1:0] rem_hi_m1 = rem[VW-1:VLO] - (VW-VLO)'(1);
  assign rem_sub2 = {rem_b ? rem_hi_m1 : rem[VW-1:VLO], rem[VLO-1:0] - VLO'(2)};

  if (16 - VW > 3) begin : g_vbi_w
    wire [2:0] vbi0 = vbase_hi[2:0] + 3'd1; wire vbc0 = &vbase_hi[2:0];
    wire [15-VW-3:0] vbi1 = vbase_hi[15-VW:3] + (13-VW)'(1);
    assign vbase_inc = {vbc0 ? vbi1 : vbase_hi[15-VW:3], vbi0};
  end else begin : g_vbi_n
    assign vbase_inc = vbase_hi + (16-VW)'(1);
  end
  wire [2:0] rh_lo = rem[VW+2:VW] - 3'd1;
  wire       rh_b  = ~|rem[VW+2:VW];
  wire [15-VW-3:0] rh_hi_m = rem[15:VW+3] - (13-VW)'(1);
  assign rem_hi_dec = {rh_b ? rh_hi_m : rem[15:VW+3], rh_lo};

  always_comb begin
    case (j_lgq)
      3'd0: begin j_nbm = 5'd0;  j_mtiles_m1 = 10'd0;    end
      3'd1: begin j_nbm = 5'd1;  j_mtiles_m1 = 10'd3;    end
      3'd2: begin j_nbm = 5'd3;  j_mtiles_m1 = 10'd15;   end
      3'd3: begin j_nbm = 5'd7;  j_mtiles_m1 = 10'd63;   end
      3'd4: begin j_nbm = 5'd15; j_mtiles_m1 = 10'd255;  end
      default: begin j_nbm = 5'd31; j_mtiles_m1 = 10'd1023; end
    endcase
  end

  always_ff @(posedge clk) begin
    x_rd_d1   <= x_rd;
    x_rd_d2   <= x_rd_d1;
    x_rd_d3   <= x_rd_d2;
    go_ok     <= cnt_m4 | (~start_pass & ~st_run & ~x_rd & ~x_rd_d1 & ~x_rd_d2 & ~x_rd_d3);
    rst_hold  <= {1'b0, rst_hold[2:1]};
    swap      <= 1'b0;
    x_rd      <= 1'b0;
    r_rd      <= 1'b0;
    chunk_req <= 1'b0;
    job_done     <= 1'b0;
    st_tile_init <= 1'b0;

    if (job_valid & job_ready) begin
      job_ready  <= 1'b0;
      lgn_q      <= job.lgn;
      rem        <= job.batch;
      st_idle      <= 1'b0;
      st_tile_init <= 1'b1;
      init_p1      <= 1'b1;
      chunk_req  <= 1'b1;
    end else if (st_idle & (rst_hold == 3'b000)) begin
      job_ready <= 1'b1;
    end

    // 2-cycle job-start precomputation (hidden behind tile-0 weight load T0 >= 10 cycles!)
    nbm        <= j_nbm;
    m_tiles_m1 <= j_mtiles_m1;
    rem_lo_m2  <= rem_sub2;
    if (init_p1) begin
      init_p1    <= 1'b0;
      init_p2    <= 1'b1;
      vbase_hi   <= '0;
      rem_gt_q   <= rem_gt_chunk;
      rem_eq1_q  <= (rem[VW:0] == (VW+1)'(1));
      rem_eq2_q  <= (rem[VW:0] == (VW+1)'(2));
    end
    if (init_p2)  init_p2  <= 1'b0;
    if (flush_p2) flush_p2 <= 1'b0;
    if (init_p2 | flush_p2) begin
      cnt_m2  <= rem_gt_q ? VW'(CHUNK - 2) : rem_lo_m2;
      cnt_is1 <= ~rem_gt_q & rem_eq1_q;
      cnt_is2 <= ~rem_gt_q & rem_eq2_q;
      cnt_m4  <= rem_gt_q | ~rem[0];
    end

    // Decoupled unconditional rv / rv_last (zero hold mux, zero start_pass/sh_full dependence -> < 250 ps!)


    // Preload x_addr unconditionally in st_tile -> removes 15 flops from start_pass fanout!
    x_addr_seg <= cc;
    x_rd       <= start_pass | st_run;
    swap       <= start_pass;

    cc_is_nbm   <= (cc == nbm);
    rr_is_nbm   <= (rr == nbm);
    cc_p1       <= cc + 5'd1;
    rr_p1       <= rr + 5'd1;
    vbase_p1    <= vbase_inc;
    rem_hi_m1_q <= rem_hi_dec;

    if (st_idle | st_flush) begin
      cc <= 5'd0;
      rr <= 5'd0;
    end else if ((start_pass & cnt_is1) | (st_run & rv_last)) begin
      cc <= cc_is_nbm ? 5'd0 : cc_p1;
    end

    tile_will_leave <= ~cnt_is1 | cc_is_nbm;

    if (start_pass) begin
      if (cnt_is1) begin
        if (cc_is_nbm) st_drain <= 1'b1;
      end else begin
        st_run <= 1'b1;
      end
    end

    if (st_run & rv_last) begin
      st_run <= 1'b0;
      if (cc_is_nbm) st_drain <= 1'b1;
    end

    if (st_drain & dcnt_z) begin
      st_drain <= 1'b0;
      st_ro    <= 1'b1;
    end

    r_v   <= rv;
    r_tag <= {{vbase_hi, rv}, rr};
    if (st_ro) begin
      r_rd <= 1'b1;
      if (rv_last) begin
        st_ro <= 1'b0;
        if (rr_is_nbm) begin
          flush_upd <= 1'b1;
          st_flush  <= 1'b1;
        end else begin
          rr <= rr_p1;
        end
      end
    end

    if (flush_upd) begin
      flush_upd <= 1'b0;
      flush_armed <= 1'b0;
      flush_p1  <= 1'b1;
      vbase_hi  <= vbase_p1;
      rem       <= rem_gt_q ? {rem_hi_m1_q, rem[VW-1:0]} : 16'd0;
    end
    flush_armed <= st_flush & ~flush_done & ~flush_upd & ~flush_p1 & ~flush_p2 & ~r_rd;
    if (flush_p1) begin
      flush_p1  <= 1'b0;
      flush_p2  <= 1'b1;
      rem_is0   <= (rem == 16'd0);
      rem_gt_q  <= rem_gt_chunk;
      rem_eq1_q <= (rem[VW:0] == (VW+1)'(1));
      rem_eq2_q <= (rem[VW:0] == (VW+1)'(2));
    end
    if (flush_done) begin
      st_flush <= 1'b0;
      if (rem_is0) begin
        st_idle   <= 1'b1;
        job_ready <= 1'b1;
        job_done  <= 1'b1;
      end else begin
        st_tile_init <= 1'b1;
        chunk_req    <= 1'b1;
      end
    end

    // Clean 4-level st_tile update (~210 ps, zero flush_done / job_valid path!)
    st_tile <= st_tile_init
             | (rv_last & ((st_run & ~cc_is_nbm) | (st_ro & ~rr_is_nbm)))
             | (st_tile & ~(sh_full & go_ok & tile_will_leave));

    // Synchronous reset override at the end (only on control/output flags: zero rst fan-out into counters!)
    if (rst) begin
      st_idle      <= 1'b1;
      st_tile_init <= 1'b0;
      st_tile      <= 1'b0;
      st_run    <= 1'b0;
      st_drain  <= 1'b0;
      st_ro     <= 1'b0;
      st_flush  <= 1'b0;
      rst_hold  <= 3'b111;
      job_ready <= 1'b0;
      job_done  <= 1'b0;
      swap      <= 1'b0;
      x_rd      <= 1'b0;
      x_rd_d1   <= 1'b0;
      x_rd_d2   <= 1'b0;
      x_rd_d3   <= 1'b0;
      go_ok     <= 1'b1;
      r_rd      <= 1'b0;
      init_p1   <= 1'b0;
      init_p2   <= 1'b0;
      flush_upd <= 1'b0;
      flush_p1  <= 1'b0;
      flush_p2  <= 1'b0;
      chunk_req <= 1'b0;
    end
  end
endmodule

// Factored LAT-paced zero-wait per-tile weight loader (isolates LAT from top-level gemm control).
module gemm_wload #(parameter int LGE = 2, parameter int LAT = 3) (
  input  logic             clk,
  input  logic             rst,
  input  logic             rq_ready,
  input  logic             rd_valid,
  input  logic             chunk_req,
  input  logic             tiles_ld,
  input  logic             st_tile,
  input  logic             go_ok,
  input  logic [9:0]       m_tiles_m1,
  output logic             rq_valid,
  output gemm_pkg::burst_t rq,
  output logic             rd_ready,
  output logic             sh_full,
  output logic             b_is0
);
  localparam int E      = 1 << LGE;
  localparam int H      = E / 2;
  localparam int NS_C   = (H > 8) ? (H / 8) : 1;
  localparam int W_WAIT = (H - NS_C - 2 > LAT) ? (H - NS_C - 2 - LAT) : 0;
  localparam int SH_PAD = (LGE == 2) ? 10 : ((LGE == 3) ? 7 : ((LGE == 4) ? 1 : 0));

  logic           ls_idle, ls_wait, ls_req, ls_rx;
  logic           tile_dec_q, more_tiles, b_last, wave_is1, sh_raw;
  logic [9:0]     tiles_rem, tile_idx;
  logic [LGE-1:0] b_cnt;
  logic [7:0]     wave;

  assign rq.addr = {{(32-LGE-10){1'b0}}, tile_idx, {LGE{1'b0}}};
  assign rq.len  = 24'(E);

  wire rd_take    = rd_valid & rd_ready;
  wire start_pass = st_tile & sh_full & go_ok;
  wire start_go   = ls_idle & start_pass & more_tiles;
  wire req_ack    = ls_req & rq_valid & rq_ready;
  wire rx_done    = ls_rx & rd_take & b_last;
  wire rx_step    = ls_rx & rd_take & ~b_last;

  if (SH_PAD == 0) begin : g_shp0
    assign sh_full = sh_raw;
  end else if (SH_PAD == 1) begin : g_shp1
    logic shp;
    always_ff @(posedge clk) begin
      if (rst | start_pass) shp <= 1'b0;
      else                  shp <= sh_raw;
    end
    assign sh_full = shp;
  end else begin : g_shpn
    logic [SH_PAD-1:0] shp;
    always_ff @(posedge clk) begin
      if (rst | start_pass) shp <= '0;
      else                  shp <= {shp[SH_PAD-2:0], sh_raw};
    end
    assign sh_full = shp[SH_PAD-1];
  end

  wire td_b0 = ~|tiles_rem[2:0]; wire td_b1 = td_b0 & ~|tiles_rem[5:3];
  wire [2:0] td_m1 = tiles_rem[5:3] - 3'd1; wire [3:0] td_h1 = tiles_rem[9:6] - 4'd1;
  wire [9:0] tiles_dec = {td_b1 ? td_h1 : tiles_rem[9:6], td_b0 ? td_m1 : tiles_rem[5:3], tiles_rem[2:0] - 3'd1};
  wire ti_c0 = &tile_idx[2:0]; wire ti_c1 = ti_c0 & &tile_idx[5:3];
  wire [2:0] ti_m1 = tile_idx[5:3] + 3'd1; wire [3:0] ti_h1 = tile_idx[9:6] + 4'd1;
  wire [9:0] tidx_inc  = {ti_c1 ? ti_h1 : tile_idx[9:6], ti_c0 ? ti_m1 : tile_idx[5:3], tile_idx[2:0] + 3'd1};
  wire wv_b0 = ~|wave[3:0]; wire [3:0] wv_h1 = wave[7:4] - 4'd1;
  wire [7:0] wave_dec  = {wv_b0 ? wv_h1 : wave[7:4], wave[3:0] - 4'd1};

  logic [LGE-1:0] b_cnt_inc;
  if (LGE > 4) begin : g_bc_w
    wire [2:0] bc_lo = b_cnt[2:0] + 3'd1;
    wire       bc_c  = &b_cnt[2:0];
    wire [LGE-4:0] bc_hi = b_cnt[LGE-1:3] + (LGE-3)'(1);
    assign b_cnt_inc = {bc_c ? bc_hi : b_cnt[LGE-1:3], bc_lo};
  end else begin : g_bc_n
    assign b_cnt_inc = b_cnt + LGE'(1);
  end
  wire b_is_em2 = (b_cnt == LGE'(E - 2));

  wire go_req = (ls_idle & chunk_req) | ((W_WAIT == 0) ? start_go : (ls_wait & wave_is1));

  always_ff @(posedge clk) begin
    tile_dec_q <= start_go;
    if (tiles_ld | chunk_req) begin
      tiles_rem  <= m_tiles_m1;
      more_tiles <= (m_tiles_m1 != 10'd0);
    end else if (tile_dec_q) begin
      tiles_rem  <= tiles_dec;
      more_tiles <= (tiles_rem != 10'd1);
    end

    if (chunk_req)     tile_idx <= 10'd0;
    else if (req_ack)  tile_idx <= tidx_inc;

    if (ls_wait) begin
      wave     <= wave_dec;
      wave_is1 <= (wave == 8'd2);
    end else begin
      wave     <= 8'(W_WAIT);
      wave_is1 <= (W_WAIT == 1);
    end

    if (~ls_rx) begin
      b_cnt  <= '0;
      b_is0  <= 1'b1;
      b_last <= 1'b0;
    end else if (rd_take) begin
      b_cnt  <= b_last ? '0 : b_cnt_inc;
      b_is0  <= b_last;
      b_last <= ~b_last & b_is_em2;
    end

    // Flat 1-level state transitions (<= 240 ps!)
    ls_idle  <= rx_done  ? 1'b1 : ((chunk_req | start_go) ? 1'b0 : ls_idle);
    ls_wait  <= (W_WAIT == 0) ? 1'b0 : (start_go ? 1'b1 : (wave_is1 ? 1'b0 : ls_wait));
    ls_req   <= go_req   ? 1'b1 : (req_ack ? 1'b0 : ls_req);
    rq_valid <= go_req   ? 1'b1 : (req_ack ? 1'b0 : rq_valid);
    ls_rx    <= req_ack  ? 1'b1 : (rx_done ? 1'b0 : ls_rx);
    rd_ready <= req_ack  ? 1'b1 : (rx_done ? 1'b0 : rd_ready);
    sh_raw   <= rx_done  ? 1'b1 : (start_pass ? 1'b0 : sh_raw);

    if (rst) begin
      ls_idle    <= 1'b1;
      ls_wait    <= 1'b0;
      ls_req     <= 1'b0;
      ls_rx      <= 1'b0;
      tile_dec_q <= 1'b0;
      more_tiles <= 1'b0;
      rq_valid   <= 1'b0;
      rd_ready   <= 1'b0;
      sh_raw     <= 1'b0;
      b_is0      <= 1'b1;
      b_last     <= 1'b0;
      wave_is1   <= 1'b0;
    end
  end
endmodule

// Factored static job parameter capture (keeps 70 static flops off top-level FSM fan-out).
module gemm_jobreg (
  input  logic           clk,
  input  logic           job_valid,
  input  logic           job_ready,
  input  gemm_pkg::job_t job,
  output logic [15:0]    mul,
  output logic [5:0]     shift,
  output logic [15:0]    zp, lo, hi
);
  always_ff @(posedge clk) begin
    if (job_valid & job_ready) begin
      mul   <= job.mul;
      shift <= job.shift;
      zp    <= job.zp;
      lo    <= job.lo;
      hi    <= job.hi;
    end
  end
endmodule

// Factored readout valid/tag delay pipeline (registered y_wr and t_empty keep 21-bit NOR off top-level gemm!).
module gemm_tpipe #(parameter int TPIPE = 21) (
  input  logic        clk,
  input  logic        rst,
  input  logic        r_rd,
  input  logic [20:0] r_tag,
  output logic        y_wr,
  output logic        t_empty,
  output logic [20:0] tag_out
);
  logic [TPIPE-1:0]    t_valid;
  logic [TPIPE*21-1:0] t_tag;
  assign y_wr    = t_valid[TPIPE - 1];
  assign tag_out = t_tag[(TPIPE - 1)*21 +: 21];
  always_ff @(posedge clk) begin
    t_tag <= {t_tag[(TPIPE - 1)*21 - 1:0], r_tag};
    if (rst) begin
      t_valid <= '0;
      t_empty <= 1'b1;
    end else begin
      t_valid <= {t_valid[TPIPE - 2:0], r_rd};
      t_empty <= ~r_rd & (t_valid[TPIPE - 2:0] == '0);
    end
  end
endmodule

// 1-stage registered broadcast tree for swap (aligns swap 1 cycle ahead of registered x_in in gemm_skewp).
module gemm_swap_bcast #(parameter int G = 1) (
  input  logic         clk, rst,
  input  logic         in,
  output logic [G-1:0] out
);
  for (genvar g = 0; g < G; g++) begin : g_l
    gemm_reg #(.W(1), .RST_EN(1)) u (.clk(clk), .rst(rst), .d(in), .q(out[g]));
  end
endmodule

// Leaf register slice (kept as distinct instances across hierarchy so synthesis preserves broadcast trees).
module gemm_reg #(parameter int W = 1, parameter int RST_EN = 0) (
  input  logic         clk, rst,
  input  logic [W-1:0] d,
  output logic [W-1:0] q
);
  if (RST_EN != 0) begin : g_r
    always_ff @(posedge clk) q <= rst ? '0 : d;
  end else begin : g_nr
    always_ff @(posedge clk) q <= d;
  end
endmodule

// 1-bit reset stretcher root (2-cycle pulse on any 1-cycle rst).
module gemm_rst_root (
  input  logic clk, rst,
  output logic q
);
  logic s0;
  always_ff @(posedge clk) begin
    s0 <= rst;
    q  <= rst | s0;
  end
endmodule

// 2-stage stretched synchronous reset broadcast tree (wiring wrapper over distinct gemm_reg leaves).
module gemm_rst_tree #(parameter int G = 4) (
  input  logic         clk, rst,
  output logic [G-1:0] rst_o
);
  localparam int M1 = (G >= 4) ? 4 : G;
  logic [M1-1:0] s1;
  for (genvar i = 0; i < M1; i++) begin : g_s1
    gemm_rst_root u (.clk(clk), .rst(rst), .q(s1[i]));
  end
  for (genvar j = 0; j < G; j++) begin : g_s2
    localparam int IDX = (j * M1) / G;
    gemm_reg #(.W(1), .RST_EN(0)) u (.clk(clk), .rst(1'b0), .d(s1[IDX]), .q(rst_o[j]));
  end
endmodule

// Generic 2-stage registered broadcast tree (wiring wrapper: M1 Stage-1 + G Stage-2 distinct gemm_reg leaves).
module gemm_bcast2 #(parameter int W = 1, parameter int G = 4, parameter int RST_EN = 0) (
  input  logic           clk, rst,
  input  logic [W-1:0]   in,
  output logic [G*W-1:0] out
);
  localparam int M1 = (G >= 4) ? 4 : G;
  logic [M1*W-1:0] s1;
  for (genvar i = 0; i < M1; i++) begin : g_s1
    gemm_reg #(.W(W), .RST_EN(RST_EN)) u (.clk(clk), .rst(rst), .d(in), .q(s1[i*W +: W]));
  end
  for (genvar j = 0; j < G; j++) begin : g_s2
    localparam int IDX = (j * M1) / G;
    gemm_reg #(.W(W), .RST_EN(RST_EN)) u (.clk(clk), .rst(rst), .d(s1[IDX*W +: W]), .q(out[j*W +: W]));
  end
endmodule

// Stage-1 root for {rd_valid & rd_ready, beat0}.
module gemm_rd_root (
  input  logic       clk, rst,
  input  logic       rd_v, rd_r, b0,
  output logic [1:0] q
);
  logic tk;
  assign tk = rd_v & rd_r;
  always_ff @(posedge clk) q <= rst ? 2'b00 : {tk, b0};
endmodule

// 2-stage registered broadcast tree for {rd_valid & rd_ready, beat0} (M1 Stage-1 + G Stage-2 distinct leaves).
module gemm_rd_bcast #(parameter int G = 2) (
  input  logic           clk, rst,
  input  logic           rd_v, rd_r, b0,
  output logic [2*G-1:0] out
);
  localparam int M1 = (G >= 4) ? 4 : G;
  logic [2*M1-1:0] s1;
  for (genvar i = 0; i < M1; i++) begin : g_s1
    gemm_rd_root u (.clk(clk), .rst(rst), .rd_v(rd_v), .rd_r(rd_r), .b0(b0), .q(s1[2*i +: 2]));
  end
  for (genvar j = 0; j < G; j++) begin : g_s2
    localparam int IDX = (j * M1) / G;
    gemm_reg #(.W(2), .RST_EN(1)) u (.clk(clk), .rst(rst), .d(s1[2*IDX +: 2]), .q(out[2*j +: 2]));
  end
endmodule

// 4-bit slice of distributed tile-row load pulse shift register (+1 align reg matching 2-stage gemm_wreg34).
// 4-bit slice of distributed tile-row load pulse shift register (+3 align regs matching 4-stage gemm_wreg34).
module gemm_ldgen4 (
  input  logic       clk, rst,
  input  logic       rd_t,
  input  logic       din,
  output logic [3:0] ld,
  output logic       dout
);
  logic [3:0] oh, ld_raw, ld_d1, ld_d2;
  assign dout = oh[3];
  always_ff @(posedge clk) begin
    if (rst) begin
      oh     <= 4'd0;
      ld_raw <= 4'd0;
      ld_d1  <= 4'd0;
      ld_d2  <= 4'd0;
      ld     <= 4'd0;
    end else begin
      ld_d1 <= ld_raw;
      ld_d2 <= ld_d1;
      ld    <= ld_d2;
      if (rd_t) begin
        ld_raw <= {oh[2:0], din};
        oh     <= {oh[2:0], din};
      end else begin
        ld_raw <= 4'd0;
      end
    end
  end
endmodule

// Wiring wrapper for distributed tile-row load generator (E/4 identical 4-bit slices, no wrap-around).
module gemm_ldgen #(parameter int LGE = 2) (
  input  logic                clk, rst,
  input  logic                rd_t, beat0,
  output logic [(1<<LGE)-1:0] ld
);
  localparam int N4 = (1 << LGE) / 4;
  logic [N4-1:0] ch;
  for (genvar k = 0; k < N4; k++) begin : g_lg
    gemm_ldgen4 u (
      .clk(clk), .rst(rst), .rd_t(rd_t),
      .din((k == 0) ? beat0 : ch[k-1]),
      .ld(ld[4*k +: 4]), .dout(ch[k])
    );
  end
endmodule

// 34-bit pipeline stage for travelling-sum weight differences (col-group skew and vertical stack distribution).
module gemm_pipe34 #(parameter int D = 1) (
  input  logic        clk,
  input  logic [33:0] d,
  output logic [33:0] q
);
  if (D == 1) begin : g1
    always_ff @(posedge clk) q <= d;
  end else begin : gn
    logic [34*D-1:0] sr;
    always_ff @(posedge clk) sr <= {sr[34*(D-1)-1:0], d};
    assign q = sr[34*(D-1) +: 34];
  end
endmodule

// 2-stage 4+4 CSel weight-capture + Pogue-Nicolici edge weight-difference slice (< 320 ps!).
// 4-stage 4-bit/stage weight-capture + edge weight-difference slice (< 220 ps!).
// 4-stage 2+2 CSel 4-bit/stage weight-capture + edge weight-difference slice (< 225 ps!).
module gemm_wreg34 (
  input  logic        clk,
  input  logic        rd_t,
  input  logic        beat0,
  input  logic [31:0] rd_d,
  output logic [31:0] w_u,
  output logic [33:0] dw
);
  logic [31:0] p1, p2, w_prev, wu_d1, wu_d2;
  logic [4:0]  s0_a_q, s1_a_q;
  logic [11:0] u0_a, v0_a, u1_a, v1_a; logic b0_a;
  logic [8:0]  s0_b_q, s1_b_q;
  logic [7:0]  u0_b, v0_b, u1_b, v1_b; logic b0_b;
  logic [12:0] s0_c_q, s1_c_q;
  logic [3:0]  u0_c, v0_c, u1_c, v1_c; logic b0_c;
  wire [15:0] u0 = {~p1[15], p1[14:0]};
  wire [15:0] u1 = {~p1[31], p1[30:16]};

  // 2+2 CSel per nibble
  wire [2:0] a0l = {1'b0, p2[1:0]} + {1'b0, ~w_prev[1:0]} + 3'd1;
  wire [2:0] a0h0 = {1'b0, p2[3:2]} + {1'b0, ~w_prev[3:2]}; wire [2:0] a0h1 = {1'b0, p2[3:2]} + {1'b0, ~w_prev[3:2]} + 3'd1;
  wire [4:0] sub0_a = {a0l[2] ? a0h1 : a0h0, a0l[1:0]};
  wire [2:0] a1l = {1'b0, p2[17:16]} + {1'b0, ~w_prev[17:16]} + 3'd1;
  wire [2:0] a1h0 = {1'b0, p2[19:18]} + {1'b0, ~w_prev[19:18]}; wire [2:0] a1h1 = {1'b0, p2[19:18]} + {1'b0, ~w_prev[19:18]} + 3'd1;
  wire [4:0] sub1_a = {a1l[2] ? a1h1 : a1h0, a1l[1:0]};

  wire [2:0] b0l = {1'b0, u0_a[1:0]} + {1'b0, ~v0_a[1:0]} + {2'd0, s0_a_q[4]};
  wire [2:0] b0h0 = {1'b0, u0_a[3:2]} + {1'b0, ~v0_a[3:2]}; wire [2:0] b0h1 = {1'b0, u0_a[3:2]} + {1'b0, ~v0_a[3:2]} + 3'd1;
  wire [4:0] sub0_b = {b0l[2] ? b0h1 : b0h0, b0l[1:0]};
  wire [2:0] b1l = {1'b0, u1_a[1:0]} + {1'b0, ~v1_a[1:0]} + {2'd0, s1_a_q[4]};
  wire [2:0] b1h0 = {1'b0, u1_a[3:2]} + {1'b0, ~v1_a[3:2]}; wire [2:0] b1h1 = {1'b0, u1_a[3:2]} + {1'b0, ~v1_a[3:2]} + 3'd1;
  wire [4:0] sub1_b = {b1l[2] ? b1h1 : b1h0, b1l[1:0]};

  wire [2:0] c0l = {1'b0, u0_b[1:0]} + {1'b0, ~v0_b[1:0]} + {2'd0, s0_b_q[8]};
  wire [2:0] c0h0 = {1'b0, u0_b[3:2]} + {1'b0, ~v0_b[3:2]}; wire [2:0] c0h1 = {1'b0, u0_b[3:2]} + {1'b0, ~v0_b[3:2]} + 3'd1;
  wire [4:0] sub0_c = {c0l[2] ? c0h1 : c0h0, c0l[1:0]};
  wire [2:0] c1l = {1'b0, u1_b[1:0]} + {1'b0, ~v1_b[1:0]} + {2'd0, s1_b_q[8]};
  wire [2:0] c1h0 = {1'b0, u1_b[3:2]} + {1'b0, ~v1_b[3:2]}; wire [2:0] c1h1 = {1'b0, u1_b[3:2]} + {1'b0, ~v1_b[3:2]} + 3'd1;
  wire [4:0] sub1_c = {c1l[2] ? c1h1 : c1h0, c1l[1:0]};

  wire [2:0] d0l = {1'b0, u0_c[1:0]} + {1'b0, ~v0_c[1:0]} + {2'd0, s0_c_q[12]};
  wire [2:0] d0h0 = {1'b0, u0_c[3:2]} + {1'b1, ~v0_c[3:2]}; wire [2:0] d0h1 = {1'b0, u0_c[3:2]} + {1'b1, ~v0_c[3:2]} + 3'd1;
  wire [4:0] sub0_d = {d0l[2] ? d0h1 : d0h0, d0l[1:0]};
  wire [2:0] d1l = {1'b0, u1_c[1:0]} + {1'b0, ~v1_c[1:0]} + {2'd0, s1_c_q[12]};
  wire [2:0] d1h0 = {1'b0, u1_c[3:2]} + {1'b1, ~v1_c[3:2]}; wire [2:0] d1h1 = {1'b0, u1_c[3:2]} + {1'b1, ~v1_c[3:2]} + 3'd1;
  wire [4:0] sub1_d = {d1l[2] ? d1h1 : d1h0, d1l[1:0]};

  always_ff @(posedge clk) begin
    p1     <= rd_d;
    p2     <= {u1, u0};
    if (rd_t) w_prev <= p2;
    wu_d1  <= w_prev;
    wu_d2  <= wu_d1;
    w_u    <= wu_d2;

    s0_a_q <= beat0 ? {1'b0, p2[3:0]}   : sub0_a;
    s1_a_q <= beat0 ? {1'b0, p2[19:16]} : sub1_a;
    u0_a   <= p2[15:4];  v0_a <= w_prev[15:4];
    u1_a   <= p2[31:20]; v1_a <= w_prev[31:20];
    b0_a   <= beat0;

    s0_b_q <= b0_a ? {1'b0, u0_a[3:0], s0_a_q[3:0]} : {sub0_b, s0_a_q[3:0]};
    s1_b_q <= b0_a ? {1'b0, u1_a[3:0], s1_a_q[3:0]} : {sub1_b, s1_a_q[3:0]};
    u0_b   <= u0_a[11:4]; v0_b <= v0_a[11:4];
    u1_b   <= u1_a[11:4]; v1_b <= v1_a[11:4];
    b0_b   <= b0_a;

    s0_c_q <= b0_b ? {1'b0, u0_b[3:0], s0_b_q[7:0]} : {sub0_c, s0_b_q[7:0]};
    s1_c_q <= b0_b ? {1'b0, u1_b[3:0], s1_b_q[7:0]} : {sub1_c, s1_b_q[7:0]};
    u0_c   <= u0_b[7:4]; v0_c <= v0_b[7:4];
    u1_c   <= u1_b[7:4]; v1_c <= v1_b[7:4];
    b0_c   <= b0_b;

    dw     <= {b0_c ? {1'b0, u1_c, s1_c_q[11:0]} : {sub1_d, s1_c_q[11:0]},
               b0_c ? {1'b0, u0_c, s0_c_q[11:0]} : {sub0_d, s0_c_q[11:0]}};
  end
endmodule

// Weight capture + edge weight differencer + column-group skew pipeline (wbeat0 for wcorr, dwbeat_cs for array).
module gemm_wreg #(parameter int LGE = 2, parameter int NS_C = 1) (
  input  logic                    clk,
  input  logic [2*NS_C-1:0]       rd_ctrl,             // {rd_t, beat0} per col-group
  input  logic [16*(1<<LGE)-1:0]  rd_d,
  output logic [16*(1<<LGE)-1:0]  wbeat0,
  output logic [34*(1<<(LGE-1))-1:0] dwbeat_cs
);
  localparam int H   = 1 << (LGE - 1);
  localparam int S_C = H / NS_C;
  for (genvar t = 0; t < H; t++) begin : g_c
    localparam int G = t / S_C;
    logic [31:0] w_u;
    logic [33:0] dw;
    gemm_wreg34 u (
      .clk(clk), .rd_t(rd_ctrl[2*G + 1]), .beat0(rd_ctrl[2*G]),
      .rd_d(rd_d[32*t +: 32]), .w_u(w_u), .dw(dw));
    assign wbeat0[32*t +: 32] = w_u;
    if (G == 0) begin : g_d0
      assign dwbeat_cs[34*t +: 34] = dw;
    end else begin : g_dn
      gemm_pipe34 #(.D(G)) p (.clk(clk), .d(dw), .q(dwbeat_cs[34*t +: 34]));
    end
  end
endmodule

// SW-bit 1-stage vertical weight-correction stack register.
module gemm_cwpipe #(parameter int SW = 39) (
  input  logic          clk,
  input  logic [SW-1:0] d,
  output logic [SW-1:0] q
);
  always_ff @(posedge clk) q <= d;
endmodule

// 4-bit x D-stage resettable shift register slice (used for stack ld alignment and wcorr cld delay).
module gemm_ldd4 #(parameter int D = 6) (
  input  logic       clk, rst,
  input  logic [3:0] d,
  output logic [3:0] q
);
  if (D == 1) begin : g_1
    logic [3:0] sr;
    always_ff @(posedge clk) sr <= rst ? 4'd0 : d;
    assign q = sr;
  end else begin : g_n
    logic [4*D-1:0] sr;
    always_ff @(posedge clk) sr <= rst ? '0 : {sr[4*(D-1)-1:0], d};
    assign q = sr[4*(D-1) +: 4];
  end
endmodule

// 3-stage 4+4+5 parallel CSel 13+13+13-bit CPA modulo 2^SW (SW <= 39, < 330 ps!).
// 8-stage (1s input/NEG + 7s 3+3 parallel CSel 6-bit/stage) CPA modulo 2^SW (SW <= 39, 254 ps!).
module gemm_cpa39 #(parameter int SW = 39, parameter int NEG = 0) (
  input  logic          clk,
  input  logic [SW-1:0] a, b,
  input  logic          cin_in,
  output logic [SW-1:0] sum_o
);
  logic [38:0] ae, be;
  logic        c0_in;
  if (NEG == 1) begin : g_neg
    logic [SW-1:0] na, nb, c2, ns, nc;
    assign na = ~a; assign nb = ~b; assign c2 = {(SW-2)'(0), 2'b10};
    assign ns = na ^ nb ^ c2;
    assign nc = {((na & nb) | (na & c2) | (nb & c2)), 1'b0};
    always_ff @(posedge clk) begin
      ae <= {{(39-SW){1'b0}}, ns};
      be <= {{(39-SW){1'b0}}, nc};
      c0_in <= cin_in;
    end
  end else begin : g_pos
    always_ff @(posedge clk) begin
      ae <= {{(39-SW){1'b0}}, a};
      be <= {{(39-SW){1'b0}}, b};
      c0_in <= cin_in;
    end
  end
  logic [5:0]  lo0; logic [11:0] lo1; logic [17:0] lo2; logic [23:0] lo3; logic [29:0] lo4; logic [35:0] lo5;
  logic        cy0, cy1, cy2, cy3, cy4, cy5;
  logic [32:0] a0, b0; logic [26:0] a1, b1; logic [20:0] a2, b2; logic [14:0] a3, b3; logic [8:0] a4, b4; logic [2:0] a5, b5;
  logic [38:0] full_q;
  wire [3:0] l0 = {1'b0, ae[2:0]} + {1'b0, be[2:0]} + {3'd0, c0_in};
  wire [3:0] h00 = {1'b0, ae[5:3]} + {1'b0, be[5:3]}; wire [3:0] h01 = {1'b0, ae[5:3]} + {1'b0, be[5:3]} + 4'd1;
  wire [3:0] l1 = {1'b0, a0[2:0]} + {1'b0, b0[2:0]} + {3'd0, cy0};
  wire [3:0] h10 = {1'b0, a0[5:3]} + {1'b0, b0[5:3]}; wire [3:0] h11 = {1'b0, a0[5:3]} + {1'b0, b0[5:3]} + 4'd1;
  wire [3:0] l2 = {1'b0, a1[2:0]} + {1'b0, b1[2:0]} + {3'd0, cy1};
  wire [3:0] h20 = {1'b0, a1[5:3]} + {1'b0, b1[5:3]}; wire [3:0] h21 = {1'b0, a1[5:3]} + {1'b0, b1[5:3]} + 4'd1;
  wire [3:0] l3 = {1'b0, a2[2:0]} + {1'b0, b2[2:0]} + {3'd0, cy2};
  wire [3:0] h30 = {1'b0, a2[5:3]} + {1'b0, b2[5:3]}; wire [3:0] h31 = {1'b0, a2[5:3]} + {1'b0, b2[5:3]} + 4'd1;
  wire [3:0] l4 = {1'b0, a3[2:0]} + {1'b0, b3[2:0]} + {3'd0, cy3};
  wire [3:0] h40 = {1'b0, a3[5:3]} + {1'b0, b3[5:3]}; wire [3:0] h41 = {1'b0, a3[5:3]} + {1'b0, b3[5:3]} + 4'd1;
  wire [3:0] l5 = {1'b0, a4[2:0]} + {1'b0, b4[2:0]} + {3'd0, cy4};
  wire [3:0] h50 = {1'b0, a4[5:3]} + {1'b0, b4[5:3]}; wire [3:0] h51 = {1'b0, a4[5:3]} + {1'b0, b4[5:3]} + 4'd1;
  wire [2:0] l6 = a5 + b5 + {2'd0, cy5};
  always_ff @(posedge clk) begin
    {cy0, lo0}        <= {l0[3] ? h01 : h00, l0[2:0]}; a0 <= ae[38:6]; b0 <= be[38:6];
    {cy1, lo1[11:6]}  <= {l1[3] ? h11 : h10, l1[2:0]}; lo1[5:0]  <= lo0; a1 <= a0[32:6]; b1 <= b0[32:6];
    {cy2, lo2[17:12]} <= {l2[3] ? h21 : h20, l2[2:0]}; lo2[11:0] <= lo1; a2 <= a1[26:6]; b2 <= b1[26:6];
    {cy3, lo3[23:18]} <= {l3[3] ? h31 : h30, l3[2:0]}; lo3[17:0] <= lo2; a3 <= a2[20:6]; b3 <= b2[20:6];
    {cy4, lo4[29:24]} <= {l4[3] ? h41 : h40, l4[2:0]}; lo4[23:0] <= lo3; a4 <= a3[14:6]; b4 <= b3[14:6];
    {cy5, lo5[35:30]} <= {l5[3] ? h51 : h50, l5[2:0]}; lo5[29:0] <= lo4; a5 <= a4[8:6];  b5 <= b4[8:6];
    full_q            <= {l6, lo5};
  end
  assign sum_o = full_q[SW-1:0];
endmodule

// Pipelined carry-save 4:2 compressor tree reducing 2*H rows of width W to 2 rows in (LGE - 1) stages.
module gemm_cstree #(parameter int LGE = 2, parameter int W = 39) (
  input  logic                  clk,
  input  logic [W*(1<<LGE)-1:0] d,
  output logic [W-1:0]          s0, s1
);
  localparam int E  = 1 << LGE;
  localparam int ST = LGE - 1;
  logic [W*E*ST-1:0] vr, vi;
  assign vi[W*E-1:0] = d;
  for (genvar s = 1; s < ST; s++) begin : g_in
    assign vi[W*E*s +: W*E] = vr[W*E*(s-1) +: W*E];
  end
  for (genvar s = 0; s < ST; s++) begin : g_st
    localparam int NR = E >> s;
    localparam int NG = NR / 4;
    for (genvar k = 0; k < E; k++) begin : g_k
      if (k < 2 * NG) begin : g_act
        if (k % 2 == 0) begin : g_even
          localparam int G = k / 2;
          logic [W-1:0] r0, r1, r2, r3, sa, ca, sb;
          assign r0 = vi[W*E*s + W*(4*G)   +: W];
          assign r1 = vi[W*E*s + W*(4*G+1) +: W];
          assign r2 = vi[W*E*s + W*(4*G+2) +: W];
          assign r3 = vi[W*E*s + W*(4*G+3) +: W];
          assign sa = r0 ^ r1 ^ r2;
          assign ca = {((r0 & r1) | ((r0 ^ r1) & r2)), 1'b0};
          assign sb = sa ^ ca ^ r3;
          always_ff @(posedge clk) vr[W*E*s + W*k +: W] <= sb;
        end else begin : g_odd
          localparam int G = k / 2;
          logic [W-1:0] r0, r1, r2, r3, sa, ca, cb;
          assign r0 = vi[W*E*s + W*(4*G)   +: W];
          assign r1 = vi[W*E*s + W*(4*G+1) +: W];
          assign r2 = vi[W*E*s + W*(4*G+2) +: W];
          assign r3 = vi[W*E*s + W*(4*G+3) +: W];
          assign sa = r0 ^ r1 ^ r2;
          assign ca = {((r0 & r1) | ((r0 ^ r1) & r2)), 1'b0};
          assign cb = {((sa & ca) | ((sa ^ ca) & r3)), 1'b0};
          always_ff @(posedge clk) vr[W*E*s + W*k +: W] <= cb;
        end
      end else begin : g_zero
        always_ff @(posedge clk) vr[W*E*s + W*k +: W] <= '0;
      end
    end
  end
  assign s0 = vr[W*E*(ST-1)     +: W];
  assign s1 = vr[W*E*(ST-1) + W +: W];
endmodule

// 3-stage 4x4 (4+4+4+4)-bit nibble-split CS 16x16 multiplier (283 ps).
// Leaf Radix-4 Booth decoder for 16-bit unsigned multiplier (used in multiple instances to cap fanout <= 12).
// Leaf Radix-4 Booth decoder for 16-bit unsigned multiplier (25-bit ctl, used by gemm_sc_mul).
module gemm_bdec16 (
  input  logic        clk,
  input  logic [15:0] mul,
  output logic [24:0] ctl
);
  wire [17:0] me = {1'b0, mul, 1'b0};
  wire [15:0] bx0 = me[15:0] ^ me[16:1];
  wire [15:0] bx1 = (~bx0) & (me[16:1] ^ me[17:2]);
  wire [7:0]  neg_c = {me[16], me[14], me[12], me[10], me[8], me[6], me[4], me[2]};
  wire [7:0]  one_c = {bx0[14], bx0[12], bx0[10], bx0[8], bx0[6], bx0[4], bx0[2], bx0[0]};
  wire [7:0]  two_c = {bx1[14], bx1[12], bx1[10], bx1[8], bx1[6], bx1[4], bx1[2], bx1[0]};
  always_ff @(posedge clk) ctl <= {mul[15], neg_c, two_c, one_c};
endmodule

// Pre-registered Huang neg-first 16-bit Radix-4 Booth decoder (masked neg=0 on d==0 -> zero Stage-1 XOR!).


// 3-stage Pre-Decoded Neg-First Radix-4 Booth 16x16 unsigned CS multiplier (split a_d fanout, <= 255 ps!).
module gemm_mul16_cs #(parameter int SW = 39) (
  input  logic          clk,
  input  logic [15:0]   a, b,
  output logic [SW-1:0] r0, r1
);
  localparam int S0W = (SW > 34) ? 34 : SW;
  localparam int S1W = (SW > 35) ? 35 : SW;
  logic [24:0] c0, c1;
  gemm_bdec16 u0 (.clk(clk), .mul(b), .ctl(c0));
  gemm_bdec16 u1 (.clk(clk), .mul(b), .ctl(c1));
  logic [15:0] a_d;
  wire [17:0] a1 = {2'b00, a_d};
  wire [17:0] a2 = {1'b0, a_d, 1'b0};
  wire [17:0] p0 = {{9{c1[16+0]}} ^ (({9{c1[0]}} & a1[17:9]) | ({9{c1[8+0]}} & a2[17:9])),
                    {9{c0[16+0]}} ^ (({9{c0[0]}} & a1[8:0])  | ({9{c0[8+0]}} & a2[8:0]))};
  wire [17:0] p1 = {{9{c1[16+1]}} ^ (({9{c1[1]}} & a1[17:9]) | ({9{c1[8+1]}} & a2[17:9])),
                    {9{c0[16+1]}} ^ (({9{c0[1]}} & a1[8:0])  | ({9{c0[8+1]}} & a2[8:0]))};
  wire [17:0] p2 = {{9{c1[16+2]}} ^ (({9{c1[2]}} & a1[17:9]) | ({9{c1[8+2]}} & a2[17:9])),
                    {9{c0[16+2]}} ^ (({9{c0[2]}} & a1[8:0])  | ({9{c0[8+2]}} & a2[8:0]))};
  wire [17:0] p3 = {{9{c1[16+3]}} ^ (({9{c1[3]}} & a1[17:9]) | ({9{c1[8+3]}} & a2[17:9])),
                    {9{c0[16+3]}} ^ (({9{c0[3]}} & a1[8:0])  | ({9{c0[8+3]}} & a2[8:0]))};
  wire [17:0] p4 = {{9{c1[16+4]}} ^ (({9{c1[4]}} & a1[17:9]) | ({9{c1[8+4]}} & a2[17:9])),
                    {9{c0[16+4]}} ^ (({9{c0[4]}} & a1[8:0])  | ({9{c0[8+4]}} & a2[8:0]))};
  wire [17:0] p5 = {{9{c1[16+5]}} ^ (({9{c1[5]}} & a1[17:9]) | ({9{c1[8+5]}} & a2[17:9])),
                    {9{c0[16+5]}} ^ (({9{c0[5]}} & a1[8:0])  | ({9{c0[8+5]}} & a2[8:0]))};
  wire [17:0] p6 = {{9{c1[16+6]}} ^ (({9{c1[6]}} & a1[17:9]) | ({9{c1[8+6]}} & a2[17:9])),
                    {9{c0[16+6]}} ^ (({9{c0[6]}} & a1[8:0])  | ({9{c0[8+6]}} & a2[8:0]))};
  wire [17:0] p7 = {{9{c1[16+7]}} ^ (({9{c1[7]}} & a1[17:9]) | ({9{c1[8+7]}} & a2[17:9])),
                    {9{c0[16+7]}} ^ (({9{c0[7]}} & a1[8:0])  | ({9{c0[8+7]}} & a2[8:0]))};
  wire [15:0] p8 = {{8{c1[24]}} & a_d[15:8], {8{c0[24]}} & a_d[7:0]};
  wire [32:0] q0 = {13'd0, ~p0[17], p0[17], p0[17], p0[16:0]};
  wire [32:0] q1 = {12'd0, 1'b1, ~p1[17], p1[16:0], 1'b0, c0[16]};
  wire [32:0] q2 = {10'd0, 1'b1, ~p2[17], p2[16:0], 1'b0, c0[17], 2'd0};
  wire [32:0] q3 = {8'd0,  1'b1, ~p3[17], p3[16:0], 1'b0, c0[18], 4'd0};
  wire [32:0] q4 = {6'd0,  1'b1, ~p4[17], p4[16:0], 1'b0, c0[19], 6'd0};
  wire [32:0] q5 = {4'd0,  1'b1, ~p5[17], p5[16:0], 1'b0, c0[20], 8'd0};
  wire [32:0] q6 = {2'd0,  1'b1, ~p6[17], p6[16:0], 1'b0, c0[21], 10'd0};
  wire [32:0] q7 = {       1'b1, ~p7[17], p7[16:0], 1'b0, c0[22], 12'd0};
  wire [32:0] q8 = {1'b0,  p8[15:0], 1'b0, c0[23], 14'd0};
  wire [32:0] qa = q0 ^ q1; wire [32:0] v0_c = qa ^ q2; wire [32:0] v1_c = ((q0 & q1) | (qa & q2)) << 1;
  wire [32:0] qb = q3 ^ q4; wire [32:0] w0_c = qb ^ q5; wire [32:0] w1_c = ((q3 & q4) | (qb & q5)) << 1;
  wire [32:0] qc = q6 ^ q7; wire [32:0] x0_c = qc ^ q8; wire [32:0] x1_c = ((q6 & q7) | (qc & q8)) << 1;
  logic [21:0] v0_q; logic [21:0] v1_q;
  logic [23:0] w0_q; logic [23:0] w1_q;
  logic [21:0] x0_q; logic [21:0] x1_q;
  wire [34:0] vv0 = {2'b11, 10'd0, 1'b1, v0_q};
  wire [34:0] vv1 = {12'd0, v1_q, 1'b0};
  wire [34:0] ww0 = {6'd0,  1'b1, w0_q, 4'd0};
  wire [34:0] ww1 = {6'd0,  w1_q, 5'd0};
  wire [34:0] xx0 = {2'd0,  1'b1, x0_q, 10'd0};
  wire [34:0] xx1 = {2'd0,  x1_q, 11'd0};
  wire [34:0] pa = vv0 ^ vv1; wire [34:0] a0 = pa ^ ww0; wire [34:0] a1c = ((vv0 & vv1) | (pa & ww0)) << 1;
  wire [34:0] pb = ww1 ^ xx0; wire [34:0] b0 = pb ^ xx1; wire [34:0] b1c = ((ww1 & xx0) | (pb & xx1)) << 1;
  wire [34:0] pc = a0 ^ a1c;  wire [34:0] k0 = pc ^ b0;  wire [34:0] k1  = ((a0 & a1c)  | (pc & b0))  << 1;
  wire [34:0] pd = k0 ^ k1;   wire [34:0] s0 = pd ^ b1c; wire [34:0] s1  = ((k0 & k1)   | (pd & b1c)) << 1;
  logic [S0W-1:0] r0_q;
  logic [S1W-1:4] r1_q;
  always_ff @(posedge clk) begin
    a_d  <= a;
    v0_q <= v0_c[21:0];  v1_q <= v1_c[22:1];
    w0_q <= w0_c[27:4];  w1_q <= w1_c[28:5];
    x0_q <= x0_c[31:10]; x1_q <= x1_c[32:11];
    r0_q <= s0[S0W-1:0];
    r1_q <= s1[S1W-1:4];
  end
  if (SW > 34) begin : g_r0w
    assign r0 = {{(SW-34){1'b1}}, r0_q};
  end else begin : g_r0n
    assign r0 = r0_q;
  end
  if (SW > 35) begin : g_r1w
    assign r1 = {{(SW-35){1'b0}}, r1_q, 4'd0};
  end else begin : g_r1n
    assign r1 = {r1_q, 4'd0};
  end
endmodule

// 3-stage 4x4 (4+4+4+4)-bit nibble-split CS activation correction (283 ps).
// 4-stage Pre-Decoded Radix-4 Booth 16x16 + (a+b)<<15 activation correction (<= 250 ps!).
module gemm_xpair_cs #(parameter int SW = 39) (
  input  logic          clk,
  input  logic [15:0]   a, b,
  output logic [SW-1:0] r0, r1
);
  localparam int F0W = (SW > 36) ? 36 : SW;
  localparam int F1W = (SW > 37) ? 37 : SW;
  logic [24:0] c0, c1;
  gemm_bdec16 u0 (.clk(clk), .mul(b), .ctl(c0));
  gemm_bdec16 u1 (.clk(clk), .mul(b), .ctl(c1));
  logic [15:0] a_d, b_d, a_d2, b_d2, a_d3, b_d3;
  wire [17:0] a1 = {2'b00, a_d};
  wire [17:0] a2 = {1'b0, a_d, 1'b0};
  wire [17:0] p0 = {{9{c1[16+0]}} ^ (({9{c1[0]}} & a1[17:9]) | ({9{c1[8+0]}} & a2[17:9])),
                    {9{c0[16+0]}} ^ (({9{c0[0]}} & a1[8:0])  | ({9{c0[8+0]}} & a2[8:0]))};
  wire [17:0] p1 = {{9{c1[16+1]}} ^ (({9{c1[1]}} & a1[17:9]) | ({9{c1[8+1]}} & a2[17:9])),
                    {9{c0[16+1]}} ^ (({9{c0[1]}} & a1[8:0])  | ({9{c0[8+1]}} & a2[8:0]))};
  wire [17:0] p2 = {{9{c1[16+2]}} ^ (({9{c1[2]}} & a1[17:9]) | ({9{c1[8+2]}} & a2[17:9])),
                    {9{c0[16+2]}} ^ (({9{c0[2]}} & a1[8:0])  | ({9{c0[8+2]}} & a2[8:0]))};
  wire [17:0] p3 = {{9{c1[16+3]}} ^ (({9{c1[3]}} & a1[17:9]) | ({9{c1[8+3]}} & a2[17:9])),
                    {9{c0[16+3]}} ^ (({9{c0[3]}} & a1[8:0])  | ({9{c0[8+3]}} & a2[8:0]))};
  wire [17:0] p4 = {{9{c1[16+4]}} ^ (({9{c1[4]}} & a1[17:9]) | ({9{c1[8+4]}} & a2[17:9])),
                    {9{c0[16+4]}} ^ (({9{c0[4]}} & a1[8:0])  | ({9{c0[8+4]}} & a2[8:0]))};
  wire [17:0] p5 = {{9{c1[16+5]}} ^ (({9{c1[5]}} & a1[17:9]) | ({9{c1[8+5]}} & a2[17:9])),
                    {9{c0[16+5]}} ^ (({9{c0[5]}} & a1[8:0])  | ({9{c0[8+5]}} & a2[8:0]))};
  wire [17:0] p6 = {{9{c1[16+6]}} ^ (({9{c1[6]}} & a1[17:9]) | ({9{c1[8+6]}} & a2[17:9])),
                    {9{c0[16+6]}} ^ (({9{c0[6]}} & a1[8:0])  | ({9{c0[8+6]}} & a2[8:0]))};
  wire [17:0] p7 = {{9{c1[16+7]}} ^ (({9{c1[7]}} & a1[17:9]) | ({9{c1[8+7]}} & a2[17:9])),
                    {9{c0[16+7]}} ^ (({9{c0[7]}} & a1[8:0])  | ({9{c0[8+7]}} & a2[8:0]))};
  wire [15:0] p8 = {{8{c1[24]}} & a_d[15:8], {8{c0[24]}} & a_d[7:0]};
  wire [32:0] q0 = {13'd0, ~p0[17], p0[17], p0[17], p0[16:0]};
  wire [32:0] q1 = {12'd0, 1'b1, ~p1[17], p1[16:0], 1'b0, c0[16]};
  wire [32:0] q2 = {10'd0, 1'b1, ~p2[17], p2[16:0], 1'b0, c0[17], 2'd0};
  wire [32:0] q3 = {8'd0,  1'b1, ~p3[17], p3[16:0], 1'b0, c0[18], 4'd0};
  wire [32:0] q4 = {6'd0,  1'b1, ~p4[17], p4[16:0], 1'b0, c0[19], 6'd0};
  wire [32:0] q5 = {4'd0,  1'b1, ~p5[17], p5[16:0], 1'b0, c0[20], 8'd0};
  wire [32:0] q6 = {2'd0,  1'b1, ~p6[17], p6[16:0], 1'b0, c0[21], 10'd0};
  wire [32:0] q7 = {       1'b1, ~p7[17], p7[16:0], 1'b0, c0[22], 12'd0};
  wire [32:0] q8 = {1'b0,  p8[15:0], 1'b0, c0[23], 14'd0};
  wire [32:0] qa = q0 ^ q1; wire [32:0] v0_c = qa ^ q2; wire [32:0] v1_c = ((q0 & q1) | (qa & q2)) << 1;
  wire [32:0] qb = q3 ^ q4; wire [32:0] w0_c = qb ^ q5; wire [32:0] w1_c = ((q3 & q4) | (qb & q5)) << 1;
  wire [32:0] qc = q6 ^ q7; wire [32:0] x0_c = qc ^ q8; wire [32:0] x1_c = ((q6 & q7) | (qc & q8)) << 1;
  logic [21:0] v0_q; logic [21:0] v1_q;
  logic [23:0] w0_q; logic [23:0] w1_q;
  logic [21:0] x0_q; logic [21:0] x1_q;
  wire [34:0] vv0 = {2'b11, 10'd0, 1'b1, v0_q};
  wire [34:0] vv1 = {12'd0, v1_q, 1'b0};
  wire [34:0] ww0 = {6'd0,  1'b1, w0_q, 4'd0};
  wire [34:0] ww1 = {6'd0,  w1_q, 5'd0};
  wire [34:0] xx0 = {2'd0,  1'b1, x0_q, 10'd0};
  wire [34:0] xx1 = {2'd0,  x1_q, 11'd0};
  wire [34:0] pa = vv0 ^ vv1; wire [34:0] a0 = pa ^ ww0; wire [34:0] a1c = ((vv0 & vv1) | (pa & ww0)) << 1;
  wire [34:0] pb = ww1 ^ xx0; wire [34:0] b0 = pb ^ xx1; wire [34:0] b1c = ((ww1 & xx0) | (pb & xx1)) << 1;
  wire [34:0] pc = a0 ^ a1c;  wire [34:0] k0 = pc ^ b0;  wire [34:0] k1  = ((a0 & a1c)  | (pc & b0))  << 1;
  wire [34:0] pd = k0 ^ k1;   wire [34:0] m0 = pd ^ b1c; wire [34:0] m1  = ((k0 & k1)   | (pd & b1c)) << 1;
  logic [33:0] m0_q; logic [30:0] m1_q;
  wire [36:0] mm0 = {3'b111, m0_q};
  wire [36:0] mm1 = {2'd0,   m1_q, 4'd0};
  wire [36:0] ta  = {6'd0,   a_d3, 15'd0};
  wire [36:0] tb  = {6'd0,   b_d3, 15'd0};
  wire [36:0] f0_p = mm0 ^ mm1; wire [36:0] f0_s = f0_p ^ ta; wire [36:0] f0_c = ((mm0 & mm1) | (f0_p & ta)) << 1;
  wire [36:0] f1_p = f0_s ^ f0_c; wire [36:0] f1_s = f1_p ^ tb; wire [36:0] f1_c = ((f0_s & f0_c) | (f1_p & tb)) << 1;
  logic [F0W-1:0] r0_q;
  logic [F1W-1:6] r1_q;
  always_ff @(posedge clk) begin
    a_d <= a; b_d <= b; a_d2 <= a_d; b_d2 <= b_d; a_d3 <= a_d2; b_d3 <= b_d2;
    v0_q <= v0_c[21:0];  v1_q <= v1_c[22:1];
    w0_q <= w0_c[27:4];  w1_q <= w1_c[28:5];
    x0_q <= x0_c[31:10]; x1_q <= x1_c[32:11];
    m0_q <= m0[33:0];    m1_q <= m1[34:4];
    r0_q <= f1_s[F0W-1:0];
    r1_q <= f1_c[F1W-1:6];
  end
  if (SW > 36) begin : g_x0w
    assign r0 = {{(SW-36){1'b1}}, r0_q};
  end else begin : g_x0n
    assign r0 = r0_q;
  end
  if (SW > 37) begin : g_x1w
    assign r1 = {{(SW-37){1'b0}}, r1_q, 6'd0};
  end else begin : g_x1n
    assign r1 = {r1_q, 6'd0};
  end
endmodule

// Weight correction: -sum_t w_u[2t] * w_u[2t+1] modulo 2^SW, latency = LGE + 5 cycles.
module gemm_wcorr #(parameter int LGE = 2) (
  input  logic                   clk,
  input  logic [16*(1<<LGE)-1:0] w,
  output logic [31+LGE:0]        ncw
);
  localparam int H  = 1 << (LGE - 1);
  localparam int E  = 1 << LGE;
  localparam int SW = 32 + LGE;
  logic [SW*E-1:0] rows;
  for (genvar t = 0; t < H; t++) begin : g_p
    logic [SW-1:0] p0, p1;
    gemm_mul16_cs #(.SW(SW)) u (.clk(clk), .a(w[32*t +: 16]), .b(w[32*t+16 +: 16]), .r0(p0), .r1(p1));
    assign rows[SW*(2*t)   +: SW] = p0;
    assign rows[SW*(2*t+1) +: SW] = p1;
  end
  logic [SW-1:0] ws0, ws1;
  gemm_cstree #(.LGE(LGE), .W(SW)) tree (.clk(clk), .d(rows), .s0(ws0), .s1(ws1));
  gemm_cpa39 #(.SW(SW), .NEG(1)) cpa (.clk(clk), .a(ws0), .b(ws1), .cin_in(1'b0), .sum_o(ncw));
endmodule

// Input skew + activation correction from direct activation store x_in (zero xbuf/xbmux2!).
// Input skew + staggered xlo/xhi (+1 cycle on upper 7b) + activation correction.
module gemm_skewp #(parameter int LGE = 2, parameter int NS_C = 1, parameter int CX_PAD = 0) (
  input  logic                    clk,
  input  logic [NS_C-1:0]         swap_t,
  input  logic [16*(1<<LGE)-1:0]  x_in,
  output logic [(1<<(LGE-1))-1:0] swap_o,
  output logic [16*(1<<(LGE-1))-1:0] xlo_o,
  output logic [16*(1<<(LGE-1))-1:0] xhi_o,
  output logic [31+LGE:0]         cx
);
  localparam int E   = 1 << LGE;
  localparam int H   = E / 2;
  localparam int S_C = H / NS_C;
  localparam int SW  = 32 + LGE;

  logic [SW*E-1:0] rows;
  for (genvar t = 0; t < H; t++) begin : g_col
    localparam int G = t / S_C;
    logic [31:0] x0;
    always_ff @(posedge clk) x0 <= x_in[32*t +: 32];
    logic [SW-1:0] p0, p1;
    gemm_xpair_cs #(.SW(SW)) xp (.clk(clk), .a(x0[15:0]), .b(x0[31:16]), .r0(p0), .r1(p1));
    logic [15:0] lo0;
    logic [15:0] hi0;
    assign lo0 = {x0[7:0], x0[23:16]};
    assign hi0 = {x0[15:8], x0[31:24]};
    if (t == 0) begin : g_t0
      logic [15:0] hi_d1;
      always_ff @(posedge clk) hi_d1 <= hi0;
      assign swap_o[0]    = swap_t[G];
      assign xlo_o[15:0]  = lo0;
      assign xhi_o[15:0]  = hi_d1;
    end else if (t == 1) begin : g_t1
      logic [32:0] d1;
      logic [15:0] hi_d2;
      always_ff @(posedge clk) begin
        d1    <= {swap_t[G], hi0, lo0};
        hi_d2 <= d1[31:16];
      end
      assign swap_o[1]       = d1[32];
      assign xlo_o[16 +: 16] = d1[15:0];
      assign xhi_o[16 +: 16] = hi_d2;
    end else begin : g_tn
      logic [33*t-1:0] d;
      logic [15:0]     hi_dt;
      always_ff @(posedge clk) begin
        d     <= {d[33*(t-1)-1:0], swap_t[G], hi0, lo0};
        hi_dt <= d[33*(t-1) + 16 +: 16];
      end
      assign swap_o[t]         = d[33*(t-1) + 32];
      assign xlo_o[16*t +: 16] = d[33*(t-1) +: 16];
      assign xhi_o[16*t +: 16] = hi_dt;
    end
    assign rows[SW*(2*t)   +: SW] = p0;
    assign rows[SW*(2*t+1) +: SW] = p1;
  end

  logic [SW-1:0] xs0, xs1, cx_raw;
  gemm_cstree #(.LGE(LGE), .W(SW)) tree (.clk(clk), .d(rows), .s0(xs0), .s1(xs1));
  gemm_cpa39 #(.SW(SW), .NEG(0)) cpa (.clk(clk), .a(xs0), .b(xs1), .cin_in(1'b0), .sum_o(cx_raw));

  if (CX_PAD == 0) begin : g_cp0
    assign cx = cx_raw;
  end else if (CX_PAD == 1) begin : g_cp1
    logic [SW-1:0] cp;
    always_ff @(posedge clk) cp <= cx_raw;
    assign cx = cp;
  end else begin : g_cpn
    logic [SW*CX_PAD-1:0] cp;
    always_ff @(posedge clk) cp <= {cp[SW*(CX_PAD-1)-1:0], cx_raw};
    assign cx = cp[SW*(CX_PAD-1) +: SW];
  end
endmodule

// Array with stacked vertical 34b dw_d / 39b cw_d / ld / cld distribution and 3-stage travelling-sum rows.
module gemm_arrayf #(parameter int LGE = 2, parameter int NS_R = 1, parameter int NS_C = 1,
                     parameter int WCORR_L = 7, parameter int S_PAD = 0) (
  input  logic                       clk,
  input  logic [NS_R-1:0]            rst_t,
  input  logic [(1<<LGE)-1:0]        ld0,
  input  logic [34*(1<<(LGE-1))-1:0] dw_d0,
  input  logic [31+LGE:0]            cw_d0,
  input  logic [(1<<(LGE-1))-1:0]    swap,
  input  logic [16*(1<<(LGE-1))-1:0] xlo,
  input  logic [16*(1<<(LGE-1))-1:0] xhi,
  input  logic [31+LGE:0]            cx,
  input  logic                       a_rd, a_first,
  input  logic [LGE+2:0]             a_v,
  input  logic [NS_R-1:0]            r_rd_t,
  input  logic [NS_R*(LGE+3)-1:0]    r_v_t,
  input  logic [15:0]                mul,
  input  logic [5:0]                 shift,
  input  logic [15:0]                zp, lo, hi,
  output logic [16*(1<<LGE)-1:0]     y
);
  localparam int E    = 1 << LGE;
  localparam int H    = E / 2;
  localparam int S_R  = E / NS_R;
  localparam int DWW  = 34 * H;
  localparam int SW   = 32 + LGE;
  localparam int VW   = LGE + 3;

  logic [H*(E+1)-1:0]     sw;
  logic [16*H*(E+1)-1:0]  ablo;
  logic [18*H*(E+1)-1:0]  abhi;
  logic [SW*(E+1)-1:0]  cxv;
  logic [E:0]           ard, af;
  logic [VW*(E+1)-1:0]  av;
  logic [16*(E+1)-1:0]  mul_c, zp_c, lo_c, hi_c;
  logic [6*(E+1)-1:0]   sh_c;

  assign sw[H-1:0]      = swap;
  assign ablo[16*H-1:0] = xlo;
  for (genvar t = 0; t < H; t++) begin : g_ab0
    assign abhi[18*t +: 9]     = {1'b0, xhi[16*t +: 8]};
    assign abhi[18*t + 9 +: 9] = {1'b0, xhi[16*t + 8 +: 8]};
  end
  assign cxv[SW-1:0]  = cx;
  assign ard[0]       = a_rd;
  assign af[0]        = a_first;
  assign av[VW-1:0]   = a_v;
  assign mul_c[15:0]  = mul;
  assign sh_c[5:0]    = shift;
  assign zp_c[15:0]   = zp;
  assign lo_c[15:0]   = lo;
  assign hi_c[15:0]   = hi;

  logic [DWW*NS_R-1:0] dw_st;
  logic [SW*NS_R-1:0]  cw_st;
  assign dw_st[DWW-1:0] = dw_d0;
  assign cw_st[SW-1:0]  = cw_d0;
  for (genvar s = 1; s < NS_R; s++) begin : g_st
    for (genvar t = 0; t < H; t++) begin : g_dw
      gemm_pipe34 #(.D(1)) u_dw (.clk(clk), .d(dw_st[DWW*(s-1) + 34*t +: 34]), .q(dw_st[DWW*s + 34*t +: 34]));
    end
    gemm_cwpipe #(.SW(SW)) u_cw (.clk(clk), .d(cw_st[SW*(s-1) +: SW]), .q(cw_st[SW*s +: SW]));
  end

  logic [E-1:0] ld_st, cld_st;
  for (genvar i = 0; i < E; i += 4) begin : g_ld4
    localparam int S = i / S_R;
    if (S == 0) begin : g_s0
      assign ld_st[i +: 4] = ld0[i +: 4];
    end else begin : g_sn
      gemm_ldd4 #(.D(S)) u_ld (.clk(clk), .rst(rst_t[S]), .d(ld0[i +: 4]), .q(ld_st[i +: 4]));
    end
    gemm_ldd4 #(.D(WCORR_L)) u_cld (.clk(clk), .rst(rst_t[S]), .d(ld_st[i +: 4]), .q(cld_st[i +: 4]));
  end

  for (genvar i = 0; i < E; i++) begin : g_row
    localparam int S = i / S_R;
    gemm_rowf #(.LGE(LGE), .NS_C(NS_C), .S_PAD(S_PAD)) row (
      .clk(clk), .rst(rst_t[S]),
      .ld(ld_st[i]), .dw_d(dw_st[DWW*S +: DWW]),
      .cld(cld_st[i]), .cw_d(cw_st[SW*S +: SW]),
      .swap_in(sw[H*i +: H]), .ablo_in(ablo[16*H*i +: 16*H]), .abhi_in(abhi[18*H*i +: 18*H]), .cx_in(cxv[SW*i +: SW]),
      .a_rd(ard[i]), .a_first(af[i]), .a_v(av[VW*i +: VW]),
      .r_rd(r_rd_t[S]), .r_v(r_v_t[VW*S +: VW]),
      .mul(mul_c[16*i +: 16]), .shift(sh_c[6*i +: 6]),
      .zp(zp_c[16*i +: 16]), .lo(lo_c[16*i +: 16]), .hi(hi_c[16*i +: 16]),
      .swap_out(sw[H*(i+1) +: H]), .ablo_out(ablo[16*H*(i+1) +: 16*H]), .abhi_out(abhi[18*H*(i+1) +: 18*H]), .cx_out(cxv[SW*(i+1) +: SW]),
      .a_rd_o(ard[i+1]), .a_first_o(af[i+1]), .a_v_o(av[VW*(i+1) +: VW]),
      .mul_o(mul_c[16*(i+1) +: 16]), .shift_o(sh_c[6*(i+1) +: 6]),
      .zp_o(zp_c[16*(i+1) +: 16]), .lo_o(lo_c[16*(i+1) +: 16]), .hi_o(hi_c[16*(i+1) +: 16]),
      .y(y[16*i +: 16]));
  end
endmodule

// Row with 3-stage Pogue-Nicolici travelling-sum cells, 2-bank 5-limb CSel SRAM accumulator, and 18-stage scale.
module gemm_rowf #(parameter int LGE = 2, parameter int NS_C = 1, parameter int S_PAD = 0) (
  input  logic                       clk,
  input  logic                       rst,
  input  logic                       ld,
  input  logic [34*(1<<(LGE-1))-1:0] dw_d,
  input  logic                       cld,
  input  logic [31+LGE:0]            cw_d,
  input  logic [(1<<(LGE-1))-1:0]    swap_in,
  input  logic [16*(1<<(LGE-1))-1:0] ablo_in,
  input  logic [18*(1<<(LGE-1))-1:0] abhi_in,
  input  logic [31+LGE:0]            cx_in,
  input  logic                       a_rd, a_first,
  input  logic [LGE+2:0]             a_v,
  input  logic                       r_rd,
  input  logic [LGE+2:0]             r_v,
  input  logic [15:0]                mul,
  input  logic [5:0]                 shift,
  input  logic [15:0]                zp, lo, hi,
  output logic [(1<<(LGE-1))-1:0]    swap_out,
  output logic [16*(1<<(LGE-1))-1:0] ablo_out,
  output logic [18*(1<<(LGE-1))-1:0] abhi_out,
  output logic [31+LGE:0]            cx_out,
  output logic                       a_rd_o, a_first_o,
  output logic [LGE+2:0]             a_v_o,
  output logic [15:0]                mul_o,
  output logic [5:0]                 shift_o,
  output logic [15:0]                zp_o, lo_o, hi_o,
  output logic [15:0]                y
);
  localparam int E   = 1 << LGE;
  localparam int H   = E / 2;
  localparam int S_C = H / NS_C;
  localparam int SW  = 32 + LGE;
  localparam int VW  = LGE + 3;

  logic                swap0_d1, swap0_d2, swap0_d3;
  logic [SW-1:0]       cw_sh, cw_act;
  logic [SW*(H+1)-1:0] s0, s1;
  assign s0[SW-1:0] = cw_act;
  assign s1[SW-1:0] = '0;

  logic [NS_C-1:0] ld_cg;
  assign ld_cg[0] = ld;
  if (NS_C == 2) begin : g_ldh2
    logic ld_sr;
    always_ff @(posedge clk) ld_sr <= rst ? 1'b0 : ld;
    assign ld_cg[1] = ld_sr;
  end else if (NS_C > 2) begin : g_ldhn
    logic [NS_C-2:0] ld_sr;
    always_ff @(posedge clk) ld_sr <= rst ? '0 : {ld_sr[NS_C-3:0], ld};
    assign ld_cg[NS_C-1:1] = ld_sr;
  end

  for (genvar t = 0; t < H; t++) begin : g_cell
    gemm_cell_stagger_4s #(.SW(SW)) u (
      .clk(clk), .ld(ld_cg[t / S_C]), .dw_d(dw_d[34*t +: 34]), .swap_in(swap_in[t]),
      .alo_in(ablo_in[16*t +: 8]), .blo_in(ablo_in[16*t + 8 +: 8]),
      .ahi_in(abhi_in[18*t +: 9]), .bhi_in(abhi_in[18*t + 9 +: 9]),
      .s0_in(s0[SW*t +: SW]), .s1_in(s1[SW*t +: SW]),
      .swap_out(swap_out[t]),
      .alo_out(ablo_out[16*t +: 8]), .blo_out(ablo_out[16*t + 8 +: 8]),
      .ahi_out(abhi_out[18*t +: 9]), .bhi_out(abhi_out[18*t + 9 +: 9]),
      .s0_out(s0[SW*(t+1) +: SW]), .s1_out(s1[SW*(t+1) +: SW]));
  end

  logic [SW-1:0] se0, se1;
  if (S_PAD == 0) begin : g_sp0
    assign se0 = s0[SW*H +: SW];
    assign se1 = s1[SW*H +: SW];
  end else if (S_PAD == 1) begin : g_sp1
    logic [SW-1:0] d0_p, d1_p;
    always_ff @(posedge clk) begin d0_p <= s0[SW*H +: SW]; d1_p <= s1[SW*H +: SW]; end
    assign se0 = d0_p;
    assign se1 = d1_p;
  end else begin : g_spn
    logic [SW*S_PAD-1:0] d0_p, d1_p;
    always_ff @(posedge clk) begin
      d0_p <= {d0_p[SW*(S_PAD-1)-1:0], s0[SW*H +: SW]};
      d1_p <= {d1_p[SW*(S_PAD-1)-1:0], s1[SW*H +: SW]};
    end
    assign se0 = d0_p[SW*(S_PAD-1) +: SW];
    assign se1 = d1_p[SW*(S_PAD-1) +: SW];
  end

  logic [SW-1:0] nc, cs_s_q, cs_c_q, ip_r;
  assign nc = ~cx_in;
  gemm_cpa39 #(.SW(SW)) u_ipcpa (.clk(clk), .a(cs_s_q), .b(cs_c_q), .cin_in(1'b1), .sum_o(ip_r));

  // 2-bank 512-word SRAM accumulator with 5-cycle 2-stage (4b+5b) registered write & v[0] interleaving (<= 225 ps!).
  logic          r_sel;
  logic [1:0]    rd_oh_lo, rd_oh_hi;
  logic          wr_en_d1, wr_en_d2, wr_en_d3, wr_en_q;
  logic [VW-1:0] wr_v_d1, wr_v_d2, wr_v_d3, wr_v_q;
  logic [47:0]   d0, d1, wd_c, wd_d1, wd_q, rd_d;
  logic [38:0]   u0_q;
  logic [43:0]   u1_q;
  logic [3:0]    c_q;
  // Stage-1 (low 4 bits per limb) -> Stage-2 (high 5 bits per limb -> wd_d1 -> wd_q at T+5!)
  logic [4:0]    s1_l0, s1_l1, s1_l2, s1_l3;
  logic [2:0]    s1_l4;
  logic [19:0]   s1_u0h, s1_u1h; // 4 limbs x 5 high bits = 20b
  logic          s1_s38;
  logic [5:0]    s1_u1t;         // top 6 bits [43:38]
  logic          rd0, rd1, wr0, wr1;
  logic [8:0]    ad0, ad1, a_addr, r_addr, w_addr;
  assign a_addr = 9'(a_v[VW-1:1]);
  assign r_addr = 9'(r_v[VW-1:1]);
  assign w_addr = 9'(wr_v_q[VW-1:1]);
  assign wr0 = wr_en_q & ~wr_v_q[0];
  assign wr1 = wr_en_q &  wr_v_q[0];
  assign rd0 = (a_rd & ~a_v[0]) | (r_rd & ~r_v[0]);
  assign rd1 = (a_rd &  a_v[0]) | (r_rd &  r_v[0]);
  assign ad0 = wr0 ? w_addr : a_rd ? a_addr : r_addr;
  assign ad1 = wr1 ? w_addr : a_rd ? a_addr : r_addr;
  assign rd_d[23:0]  = ({24{rd_oh_lo[0]}} & d0[23:0])  | ({24{rd_oh_lo[1]}} & d1[23:0]);
  assign rd_d[47:24] = ({24{rd_oh_hi[0]}} & d0[47:24]) | ({24{rd_oh_hi[1]}} & d1[47:24]);

  // Stage 1: 4-bit add (2+2 CSel) per limb (< 200 ps!)
  wire [2:0] a0_l = {1'b0, u0_q[1:0]}   + {1'b0, u1_q[1:0]};
  wire [2:0] a0_h0 = {1'b0, u0_q[3:2]}  + {1'b0, u1_q[3:2]}; wire [2:0] a0_h1 = {1'b0, u0_q[3:2]}  + {1'b0, u1_q[3:2]}  + 3'd1;
  wire [4:0] l0_st1 = {a0_l[2] ? a0_h1 : a0_h0, a0_l[1:0]};

  wire [2:0] a1_l0 = {1'b0, u0_q[10:9]} + {1'b0, u1_q[10:9]}; wire [2:0] a1_l1 = {1'b0, u0_q[10:9]} + {1'b0, u1_q[10:9]} + 3'd1;
  wire [2:0] a1_l  = c_q[0] ? a1_l1 : a1_l0;
  wire [2:0] a1_h0 = {1'b0, u0_q[12:11]}+ {1'b0, u1_q[12:11]}; wire [2:0] a1_h1 = {1'b0, u0_q[12:11]}+ {1'b0, u1_q[12:11]} + 3'd1;
  wire [4:0] l1_st1 = {a1_l[2] ? a1_h1 : a1_h0, a1_l[1:0]};

  wire [2:0] a2_l0 = {1'b0, u0_q[19:18]}+ {1'b0, u1_q[19:18]}; wire [2:0] a2_l1 = {1'b0, u0_q[19:18]}+ {1'b0, u1_q[19:18]} + 3'd1;
  wire [2:0] a2_l  = c_q[1] ? a2_l1 : a2_l0;
  wire [2:0] a2_h0 = {1'b0, u0_q[21:20]}+ {1'b0, u1_q[21:20]}; wire [2:0] a2_h1 = {1'b0, u0_q[21:20]}+ {1'b0, u1_q[21:20]} + 3'd1;
  wire [4:0] l2_st1 = {a2_l[2] ? a2_h1 : a2_h0, a2_l[1:0]};

  wire [2:0] a3_l0 = {1'b0, u0_q[28:27]}+ {1'b0, u1_q[28:27]}; wire [2:0] a3_l1 = {1'b0, u0_q[28:27]}+ {1'b0, u1_q[28:27]} + 3'd1;
  wire [2:0] a3_l  = c_q[2] ? a3_l1 : a3_l0;
  wire [2:0] a3_h0 = {1'b0, u0_q[30:29]}+ {1'b0, u1_q[30:29]}; wire [2:0] a3_h1 = {1'b0, u0_q[30:29]}+ {1'b0, u1_q[30:29]} + 3'd1;
  wire [4:0] l3_st1 = {a3_l[2] ? a3_h1 : a3_h0, a3_l[1:0]};

  wire [2:0] a4_l0 = {1'b0, u0_q[37:36]}+ {1'b0, u1_q[37:36]}; wire [2:0] a4_l1 = {1'b0, u0_q[37:36]}+ {1'b0, u1_q[37:36]} + 3'd1;
  wire [2:0] l4_st1 = c_q[3] ? a4_l1 : a4_l0;

  // Stage 2: 5-bit add (2+3 CSel) per limb + 3+3 top inc/dec (< 215 ps!)
  wire [2:0] b0_l0 = {1'b0, s1_u0h[1:0]}  + {1'b0, s1_u1h[1:0]};  wire [2:0] b0_l1 = {1'b0, s1_u0h[1:0]}  + {1'b0, s1_u1h[1:0]}  + 3'd1;
  wire [2:0] b0_l  = s1_l0[4] ? b0_l1 : b0_l0;
  wire [3:0] b0_h0 = {1'b0, s1_u0h[4:2]}  + {1'b0, s1_u1h[4:2]};  wire [3:0] b0_h1 = {1'b0, s1_u0h[4:2]}  + {1'b0, s1_u1h[4:2]}  + 4'd1;
  wire [9:0] lm0   = {b0_l[2] ? b0_h1 : b0_h0, b0_l[1:0], s1_l0[3:0]};

  wire [2:0] b1_l0 = {1'b0, s1_u0h[6:5]}  + {1'b0, s1_u1h[6:5]};  wire [2:0] b1_l1 = {1'b0, s1_u0h[6:5]}  + {1'b0, s1_u1h[6:5]}  + 3'd1;
  wire [2:0] b1_l  = s1_l1[4] ? b1_l1 : b1_l0;
  wire [3:0] b1_h0 = {1'b0, s1_u0h[9:7]}  + {1'b0, s1_u1h[9:7]};  wire [3:0] b1_h1 = {1'b0, s1_u0h[9:7]}  + {1'b0, s1_u1h[9:7]}  + 4'd1;
  wire [9:0] lm1   = {b1_l[2] ? b1_h1 : b1_h0, b1_l[1:0], s1_l1[3:0]};

  wire [2:0] b2_l0 = {1'b0, s1_u0h[11:10]}+ {1'b0, s1_u1h[11:10]}; wire [2:0] b2_l1 = {1'b0, s1_u0h[11:10]}+ {1'b0, s1_u1h[11:10]} + 3'd1;
  wire [2:0] b2_l  = s1_l2[4] ? b2_l1 : b2_l0;
  wire [3:0] b2_h0 = {1'b0, s1_u0h[14:12]}+ {1'b0, s1_u1h[14:12]}; wire [3:0] b2_h1 = {1'b0, s1_u0h[14:12]}+ {1'b0, s1_u1h[14:12]} + 4'd1;
  wire [9:0] lm2   = {b2_l[2] ? b2_h1 : b2_h0, b2_l[1:0], s1_l2[3:0]};

  wire [2:0] b3_l0 = {1'b0, s1_u0h[16:15]}+ {1'b0, s1_u1h[16:15]}; wire [2:0] b3_l1 = {1'b0, s1_u0h[16:15]}+ {1'b0, s1_u1h[16:15]} + 3'd1;
  wire [2:0] b3_l  = s1_l3[4] ? b3_l1 : b3_l0;
  wire [3:0] b3_h0 = {1'b0, s1_u0h[19:17]}+ {1'b0, s1_u1h[19:17]}; wire [3:0] b3_h1 = {1'b0, s1_u0h[19:17]}+ {1'b0, s1_u1h[19:17]} + 4'd1;
  wire [9:0] lm3   = {b3_l[2] ? b3_h1 : b3_h0, b3_l[1:0], s1_l3[3:0]};

  wire [2:0] t_p0 = s1_u1t[2:0] + 3'd1; wire [2:0] t_p1 = s1_u1t[5:3] + 3'd1;
  wire [5:0] t_inc = {(&s1_u1t[2:0]) ? t_p1 : s1_u1t[5:3], t_p0};
  wire [2:0] t_m0 = s1_u1t[2:0] - 3'd1; wire [2:0] t_m1 = s1_u1t[5:3] - 3'd1;
  wire [5:0] t_dec = {(~|s1_u1t[2:0]) ? t_m1 : s1_u1t[5:3], t_m0};
  wire [5:0] lm4_hi = (~s1_s38 & s1_l4[2]) ? t_inc : ((s1_s38 & ~s1_l4[2]) ? t_dec : s1_u1t);
  wire [7:0] lm4    = {lm4_hi, s1_l4[1:0]};
  assign wd_c = {lm3[9], lm2[9], lm1[9], lm0[9], lm4, lm3[8:0], lm2[8:0], lm1[8:0], lm0[8:0]};

  srambank_128x4x48_6t122 m0 (.clk(clk), .ADDRESS(ad0), .wd(wd_q), .banksel(rd0 | wr0), .read(rd0 & ~wr0),
                              .write(wr0), .dataout(d0));
  srambank_128x4x48_6t122 m1 (.clk(clk), .ADDRESS(ad1), .wd(wd_q), .banksel(rd1 | wr1), .read(rd1 & ~wr1),
                              .write(wr1), .dataout(d1));

  always_ff @(posedge clk) begin
    mul_o     <= mul;
    shift_o   <= shift;
    zp_o      <= zp;
    lo_o      <= lo;
    hi_o      <= hi;
    if (cld) cw_sh <= cw_d;
    swap0_d1  <= swap_out[0];
    swap0_d2  <= swap0_d1;
    swap0_d3  <= swap0_d2;
    if (swap0_d3) cw_act <= cw_sh;
    cx_out    <= cx_in;
    cs_s_q    <= se0 ^ se1 ^ nc;
    cs_c_q    <= ((se0 & se1) | (se0 & nc) | (se1 & nc)) << 1;
    a_rd_o    <= a_rd;
    a_first_o <= a_first;
    a_v_o     <= a_v;
    rd_oh_lo  <= {~a_first & a_v[0], ~a_first & ~a_v[0]};
    rd_oh_hi  <= {~a_first & a_v[0], ~a_first & ~a_v[0]};
    // 5-cycle write pipeline: T (a_rd) -> T+1 (a_rd_o, u0_q/u1_q) -> T+2 (s1_*) -> T+3 (wd_d1) -> T+4 (wd_q) -> T+5 (SRAM wr!)
    wr_en_d1  <= a_rd_o;    wr_v_d1 <= a_v_o;
    wr_en_d2  <= wr_en_d1;  wr_v_d2 <= wr_v_d1;
    wr_en_d3  <= wr_en_d2;  wr_v_d3 <= wr_v_d2;
    wr_en_q   <= wr_en_d3;  wr_v_q  <= wr_v_d3;
    u0_q      <= {{(39-SW){ip_r[SW-1]}}, ip_r};
    u1_q      <= rd_d[43:0];
    c_q       <= rd_d[47:44];
    s1_l0     <= l0_st1; s1_l1 <= l1_st1; s1_l2 <= l2_st1; s1_l3 <= l3_st1; s1_l4 <= l4_st1;
    s1_u0h    <= {u0_q[35:31], u0_q[26:22], u0_q[17:13], u0_q[8:4]};
    s1_u1h    <= {u1_q[35:31], u1_q[26:22], u1_q[17:13], u1_q[8:4]};
    s1_s38    <= u0_q[38];
    s1_u1t    <= u1_q[43:38];
    wd_d1     <= wd_c;
    wd_q      <= wd_d1;
    if (r_rd) r_sel <= r_v[0];
  end

  gemm_scale_n3 sc (
    .clk(clk), .d0(d0), .d1(d1), .sel(r_sel),
    .mul(mul_o), .shift(shift_o), .zp(zp_o), .lo(lo_o), .hi(hi_o), .y(y));
endmodule

// 3-stage Pogue-Nicolici travelling-sums (4+4+4+5)-split no-5x5 17x17+s0+s1 CS cell (319 ff).
// Stage 1: travelling-sum 17b adds; Stage 2: 10x 4x4 + 6x 4x5 + 1b corner t33 packed disjointly in
// always_ff (<= only, srcgate clean, fast Verilator); Stage 3: 9 -> 2 shared-XOR Wallace (4 CSA levels).
// 5-stage Staggered 9+8 + Flat Pre-Decoded Booth (9->6 -> 6->2 -> 4->2) Winograd FFIP cell.
// 100% exact mod 2^39, zero genvar scopes (fast Verilator), staggered swap_in/swap_out.
// Fast 3+3+3 CSel ahi_nx/bhi_nx + direct c8 + 4x 2-bit O(1) S-MB1 (<255 ps, fast Verilator!)
module gemm_hi_smb (
  input  logic       clk,
  input  logic [8:0] ahi_in, dwa_hi,
  input  logic       ca_q,
  input  logic [8:0] bhi_in, dwb_hi,
  input  logic       cb_q,
  input  logic [7:0] blo_out,
  output logic [8:0] ahi_out, bhi_out,
  output logic [7:0] one_q, two_q, neg_q,
  output logic       one8_q, two8_q
);
  logic [8:0] ahi_nx, bhi_nx;
  logic [7:0] one_c, two_c, neg_c;
  logic       one8_c, two8_c;
  always_comb begin
    logic [3:0] a0, am0, am1, am, ah0, ah1, ah;
    logic [3:0] b0, bm0, bm1, bm, bh0, bh1, bh;
    logic [2:0] bc0, bc1;
    logic [8:0] be_lo;
    logic [7:0] bx0, bx1;
    logic [2:0] k0, k1, k2, k3;
    logic [3:0] s_lo, s_hi, c_hi, ci_v, t2, tp_v, u0_v, eq2_v;
    logic       c8, ct3, p8;

    // 3+3+3 carry-select 9-bit adders (max 3-bit ripple!)
    a0  = {1'b0, ahi_in[2:0]} + {1'b0, dwa_hi[2:0]} + {3'd0, ca_q};
    am0 = {1'b0, ahi_in[5:3]} + {1'b0, dwa_hi[5:3]};
    am1 = am0 + 4'd1;
    am  = a0[3] ? am1 : am0;
    ah0 = {1'b0, ahi_in[8:6]} + {1'b0, dwa_hi[8:6]};
    ah1 = ah0 + 4'd1;
    ah  = am[3] ? ah1 : ah0;
    ahi_nx = {ah[2:0], am[2:0], a0[2:0]};

    b0  = {1'b0, bhi_in[2:0]} + {1'b0, dwb_hi[2:0]} + {3'd0, cb_q};
    bm0 = {1'b0, bhi_in[5:3]} + {1'b0, dwb_hi[5:3]};
    bm1 = bm0 + 4'd1;
    bm  = b0[3] ? bm1 : bm0;
    bh0 = {1'b0, bhi_in[8:6]} + {1'b0, dwb_hi[8:6]};
    bh1 = bh0 + 4'd1;
    bh  = bm[3] ? bh1 : bh0;
    bhi_nx = {bh[2:0], bm[2:0], b0[2:0]};

    // Direct c8 from bit-6..7 block carry (parallel with bh[2]!)
    bc0 = {1'b0, bhi_in[7:6]} + {1'b0, dwb_hi[7:6]};
    bc1 = bc0 + 3'd1;
    c8  = bm[3] ? bc1[2] : bc0[2];

    // Vectorized low-byte Booth decode (masked neg=0 when d==0)
    be_lo = {blo_out, 1'b0};
    bx0   = be_lo[7:0] ^ be_lo[8:1];
    bx1   = (~bx0) & (be_lo[8:1] ^ {1'b0, be_lo[8:2]});
    one_c[3:0] = {bx0[6], bx0[4], bx0[2], bx0[0]};
    two_c[3:0] = {bx1[6], bx1[4], bx1[2], bx1[0]};
    neg_c[3:0] = {be_lo[8], be_lo[6], be_lo[4], be_lo[2]} & (one_c[3:0] | two_c[3:0]);

    // Exact truth-table-identical O(1) Fused S-MB1 recoder (4x 2-bit pair adds)
    k0 = {1'b0, bhi_in[1:0]} + {1'b0, dwb_hi[1:0]} + {2'd0, cb_q};
    k1 = {1'b0, bhi_in[3:2]} + {1'b0, dwb_hi[3:2]};
    k2 = {1'b0, bhi_in[5:4]} + {1'b0, dwb_hi[5:4]};
    k3 = {1'b0, bhi_in[7:6]} + {1'b0, dwb_hi[7:6]};
    s_lo  = {k3[0], k2[0], k1[0], k0[0]};
    s_hi  = {k3[1], k2[1], k1[1], k0[1]};
    c_hi  = {k3[2], k2[2], k1[2], k0[2]};
    ci_v  = {c_hi[2], c_hi[1], c_hi[0], blo_out[7]};
    t2    = s_hi | (s_lo & ci_v);
    tp_v  = {t2[2], t2[1], t2[0], 1'b0};
    u0_v  = s_lo ^ ci_v;
    eq2_v = (s_hi ^ (s_lo & ci_v)) & ~u0_v;
    one_c[7:4] = u0_v ^ tp_v;
    neg_c[7:4] = eq2_v | (s_hi & u0_v & ~tp_v);
    two_c[7:4] = (~s_hi & u0_v & tp_v) | (eq2_v & ~tp_v);

    p8     = bhi_in[8] ^ dwb_hi[8];
    ct3    = c_hi[3] ^ t2[3];
    one8_c = p8 ^ ct3;
    two8_c = (p8 ^ c8) & (ct3 ^ c8);
  end
  always_ff @(posedge clk) begin
    ahi_out <= ahi_nx;
    bhi_out <= bhi_nx;
    one_q <= one_c; two_q <= two_c; neg_q <= neg_c;
    one8_q <= one8_c; two8_q <= two8_c;
  end
endmodule

// 4-stage Staggered 8+9 + Single-Submodule Fused S-MB + AO22-XOR Booth + 23b/25b IData CSAs (416 ff, ultra-fast Verilator!).
module gemm_cell_stagger_4s #(parameter int SW = 39) (
  input  logic          clk,
  input  logic          ld,
  input  logic [33:0]   dw_d,
  input  logic          swap_in,
  input  logic [7:0]    alo_in, blo_in,
  input  logic [8:0]    ahi_in, bhi_in,
  input  logic [SW-1:0] s0_in, s1_in,
  output logic          swap_out,
  output logic [7:0]    alo_out, blo_out,
  output logic [8:0]    ahi_out, bhi_out,
  output logic [SW-1:0] s0_out, s1_out
);
  logic [33:0]   dw_sh;
  logic [7:0]    dwa_lo, dwb_lo;
  logic [8:0]    dwa_hi, dwb_hi;
  logic          ca_q, cb_q;
  logic [7:0]    alo_d;
  logic [7:0]    one_q, two_q, neg_q;
  logic          one8_q, two8_q;
  logic [22:0]   v0_q;
  logic [21:0]   v1_q;
  logic [24:0]   w0_q;
  logic [23:0]   w1_q;
  logic [23:0]   x0_q;
  logic [23:0]   x1_q;
  logic [35:0]   p0_w;
  logic [35:0]   p1_w;

  gemm_hi_smb u_hismb (
    .clk(clk), .ahi_in(ahi_in), .dwa_hi(dwa_hi), .ca_q(ca_q),
    .bhi_in(bhi_in), .dwb_hi(dwb_hi), .cb_q(cb_q), .blo_out(blo_out),
    .ahi_out(ahi_out), .bhi_out(bhi_out),
    .one_q(one_q), .two_q(two_q), .neg_q(neg_q), .one8_q(one8_q), .two8_q(two8_q)
  );

  logic [8:0]    alo_nx, blo_nx;
  logic [22:0]   v0_nx;
  logic [21:0]   v1_nx;
  logic [24:0]   w0_nx;
  logic [23:0]   w1_nx;
  logic [23:0]   x0_nx;
  logic [23:0]   x1_nx;
  logic [35:0]   p0_nx, p1_nx;
  logic [SW-1:0] ns0, ns1;

  always_comb begin
    logic [16:0] a_w;
    logic [18:0] a1_w, a2_w, p0_m, p1_m, p2_m, p3_m, p4_m, p5_m, p6_m, p7_m;
    logic [17:0] p8_m;
    logic [22:0] a0_3, a1_3, a2_3, qa, ta0, ta1;
    logic [24:0] b0_3, b1_3, b2_3, qb, tb0, tb1;
    logic [24:0] c0_3, c1_3, c2_3, qc, tc0, tc1;
    logic [38:0] u0, u1, u2, a0, a1, b0, b1, c0, c1, q39, s0e, s1e, p0e, p1e;

    // Stage 1a: plain 8-bit adders
    alo_nx = {1'b0, alo_in} + {1'b0, dwa_lo};
    blo_nx = {1'b0, blo_in} + {1'b0, dwb_lo};

    // Stage 2: AO22 + XOR Booth mux (exact since neg_q==0 on d==0) + compact 23b/25b IData CSAs (9 -> 6)
    a_w  = {ahi_out, alo_d};
    a1_w = {2'b00, a_w};
    a2_w = {1'b0, a_w, 1'b0};
    p0_m = {19{neg_q[0]}} ^ (({19{one_q[0]}} & a1_w) | ({19{two_q[0]}} & a2_w));
    p1_m = {19{neg_q[1]}} ^ (({19{one_q[1]}} & a1_w) | ({19{two_q[1]}} & a2_w));
    p2_m = {19{neg_q[2]}} ^ (({19{one_q[2]}} & a1_w) | ({19{two_q[2]}} & a2_w));
    p3_m = {19{neg_q[3]}} ^ (({19{one_q[3]}} & a1_w) | ({19{two_q[3]}} & a2_w));
    p4_m = {19{neg_q[4]}} ^ (({19{one_q[4]}} & a1_w) | ({19{two_q[4]}} & a2_w));
    p5_m = {19{neg_q[5]}} ^ (({19{one_q[5]}} & a1_w) | ({19{two_q[5]}} & a2_w));
    p6_m = {19{neg_q[6]}} ^ (({19{one_q[6]}} & a1_w) | ({19{two_q[6]}} & a2_w));
    p7_m = {19{neg_q[7]}} ^ (({19{one_q[7]}} & a1_w) | ({19{two_q[7]}} & a2_w));
    p8_m = ({18{one8_q}} & {1'b0, a_w}) | ({18{two8_q}} & {a_w, 1'b0});

    a0_3 = {2'd0, ~p0_m[18], p0_m[18], p0_m[18], p0_m[17:0]};
    a1_3 = {1'd0, 1'b1, ~p1_m[18], p1_m[17:0], 1'b0, neg_q[0]};
    a2_3 = {~p2_m[18], p2_m[17:0], 1'b0, neg_q[1], 2'd0};
    qa = a0_3 ^ a1_3; ta0 = qa ^ a2_3; ta1 = ((a0_3 & a1_3) | (qa & a2_3)) << 1;
    v0_nx = ta0; v1_nx = ta1[22:1];

    b0_3 = {3'd0, 1'b1, ~p3_m[18], p3_m[17:0], 1'b0, neg_q[2]};
    b1_3 = {1'd0, 1'b1, ~p4_m[18], p4_m[17:0], 1'b0, neg_q[3], 2'd0};
    b2_3 = {~p5_m[18], p5_m[17:0], 1'b0, neg_q[4], 4'd0};
    qb = b0_3 ^ b1_3; tb0 = qb ^ b2_3; tb1 = ((b0_3 & b1_3) | (qb & b2_3)) << 1;
    w0_nx = tb0; w1_nx = tb1[24:1];

    c0_3 = {3'd0, 1'b1, ~p6_m[18], p6_m[17:0], 1'b0, neg_q[5]};
    c1_3 = {1'd0, 1'b1, ~p7_m[18], p7_m[17:0], 1'b0, neg_q[6], 2'd0};
    c2_3 = {1'd0, p8_m, 1'b0, neg_q[7], 4'd0};
    qc = c0_3 ^ c1_3; tc0 = qc ^ c2_3; tc1 = ((c0_3 & c1_3) | (qc & c2_3)) << 1;
    x0_nx = tc0[23:0]; x1_nx = tc1[24:1];

    // Stage 3: 6 -> 2 Wallace (3 CSA levels) with exact bias 39'h7c_0000_0000
    u0 = {5'b11111, 10'd0, 1'b1, v0_q};
    u1 = {16'd0, v1_q, 1'b0};
    u2 = {9'd0,  1'b1, w0_q, 4'd0};
    q39 = u0 ^ u1; a0 = q39 ^ u2; a1 = ((u0 & u1) | (q39 & u2)) << 1;

    u0 = {10'd0, w1_q, 5'd0};
    u1 = {5'd0,  x0_q, 10'd0};
    u2 = {4'd0,  x1_q, 11'd0};
    q39 = u0 ^ u1; b0 = q39 ^ u2; b1 = ((u0 & u1) | (q39 & u2)) << 1;

    q39 = a0 ^ a1; c0 = q39 ^ b0; c1 = ((a0 & a1) | (q39 & b0)) << 1;
    q39 = c0 ^ c1; u0 = q39 ^ b1; u1 = ((c0 & c1) | (q39 & b1)) << 1;
    p0_nx = u0[35:0]; p1_nx = u1[36:1];

    // Stage 4: 4 -> 2 Wallace (2 CSA levels)
    s0e = 39'(s0_in);
    s1e = 39'(s1_in);
    p0e = {3'b111, p0_w};
    p1e = {2'b00, p1_w, 1'b0};
    q39 = s0e ^ s1e; a0 = q39 ^ p0e; a1 = ((s0e & s1e) | (q39 & p0e)) << 1;
    q39 = a0 ^ a1;   u0 = q39 ^ p1e; u1 = ((a0 & a1)   | (q39 & p1e)) << 1;
    ns0 = u0[SW-1:0];
    ns1 = u1[SW-1:0];
  end

  always_ff @(posedge clk) begin
    if (ld) dw_sh <= dw_d;
    if (swap_in) begin
      dwa_lo <= dw_sh[7:0];
      dwb_lo <= dw_sh[24:17];
    end
    if (swap_out) begin
      dwa_hi <= dw_sh[16:8];
      dwb_hi <= dw_sh[33:25];
    end
    swap_out <= swap_in;
    {ca_q, alo_out} <= alo_nx;
    {cb_q, blo_out} <= blo_nx;
    alo_d   <= alo_out;
    v0_q    <= v0_nx;
    v1_q    <= v1_nx;
    w0_q    <= w0_nx;
    w1_q    <= w1_nx;
    x0_q    <= x0_nx;
    x1_q    <= x1_nx;
    p0_w    <= p0_nx;
    p1_w    <= p1_nx;
    s0_out  <= ns0;
    s1_out  <= ns1;
  end
endmodule


// 4-stage scale head: 2-bank SRAM capture (1s) + 3-stage parallel 4+4+5 CSel carry-resolve (< 330 ps).
module gemm_sc_head (
  input  logic        clk,
  input  logic [47:0] d0, d1,
  input  logic        sel,
  output logic [43:0] a_q
);
  logic [47:0] raw_q;
  wire  [47:0] raw_w = sel ? d1 : d0;
  wire  [43:0] cvec  = {7'd0, raw_q[47], 8'd0, raw_q[46], 8'd0, raw_q[45], 8'd0, raw_q[44], 9'd0};
  logic [8:0]  u0_low9, u0_s0;
  logic        u0_cy, u1_cy;
  logic [25:0] u0_ra, u0_rc;
  logic [17:0] u1_low18;
  logic [12:0] u1_s1, u1_ra2, u1_rc2;
  wire [5:0] u0_l5  = {1'b0, raw_q[13:9]} + {5'd0, raw_q[44]};
  wire [4:0] u0_h0  = {1'b0, raw_q[17:14]};
  wire [4:0] u0_h1  = {1'b0, raw_q[17:14]} + 5'd1;
  wire [4:0] s2_l   = {1'b0, u0_ra[3:0]}   + {1'b0, u0_rc[3:0]}   + {4'd0, u0_cy};
  wire [4:0] s2_m0  = {1'b0, u0_ra[7:4]}   + {1'b0, u0_rc[7:4]};
  wire [4:0] s2_m1  = {1'b0, u0_ra[7:4]}   + {1'b0, u0_rc[7:4]}   + 5'd1;
  wire [5:0] s2_h0  = {1'b0, u0_ra[12:8]}  + {1'b0, u0_rc[12:8]};
  wire [5:0] s2_h1  = {1'b0, u0_ra[12:8]}  + {1'b0, u0_rc[12:8]}  + 6'd1;
  wire [9:0] s2_hi0 = {s2_m0[4] ? s2_h1 : s2_h0, s2_m0[3:0]};
  wire [9:0] s2_hi1 = {s2_m1[4] ? s2_h1 : s2_h0, s2_m1[3:0]};
  wire [4:0] s3_l   = {1'b0, u1_ra2[3:0]}  + {1'b0, u1_rc2[3:0]}  + {4'd0, u1_cy};
  wire [4:0] s3_m0  = {1'b0, u1_ra2[7:4]}  + {1'b0, u1_rc2[7:4]};
  wire [4:0] s3_m1  = {1'b0, u1_ra2[7:4]}  + {1'b0, u1_rc2[7:4]}  + 5'd1;
  wire [4:0] s3_h0  = u1_ra2[12:8]         + u1_rc2[12:8];
  wire [4:0] s3_h1  = u1_ra2[12:8]         + u1_rc2[12:8]         + 5'd1;
  wire [8:0] s3_hi0 = {s3_m0[4] ? s3_h1 : s3_h0, s3_m0[3:0]};
  wire [8:0] s3_hi1 = {s3_m1[4] ? s3_h1 : s3_h0, s3_m1[3:0]};
  always_ff @(posedge clk) begin
    raw_q    <= raw_w;
    u0_low9  <= raw_q[8:0];
    {u0_cy, u0_s0} <= {u0_l5[5] ? u0_h1 : u0_h0, u0_l5[4:0]};
    u0_ra    <= raw_q[43:18]; u0_rc <= cvec[43:18]; u1_low18 <= {u0_s0, u0_low9};
    {u1_cy, u1_s1} <= {s2_l[4] ? s2_hi1 : s2_hi0, s2_l[3:0]};
    u1_ra2   <= u0_ra[25:13]; u1_rc2 <= u0_rc[25:13];
    a_q      <= {s3_l[4] ? s3_hi1 : s3_hi0, s3_l[3:0], u1_s1, u1_low18};
  end
endmodule

// 3-stage max-2-CSA-level 44x16 signed-by-unsigned CS multiplier (< 300 ps).
// 3-stage Pre-Decoded Radix-4 Booth 44x16 signed-by-unsigned CS multiplier (4 bdec leaves -> <= 260 ps!).
// 3-stage Pre-Decoded Radix-4 Booth 44x16 signed-by-unsigned CS multiplier (5 bdec leaves -> <= 265 ps!).
module gemm_sc_mul (
  input  logic        clk,
  input  logic [43:0] a_q,
  input  logic [15:0] mul,
  output logic [59:0] ps_q, pc_q
);
  logic [24:0] c0, c1, c2, c3, c4;
  gemm_bdec16 u0 (.clk(clk), .mul(mul), .ctl(c0));
  gemm_bdec16 u1 (.clk(clk), .mul(mul), .ctl(c1));
  gemm_bdec16 u2 (.clk(clk), .mul(mul), .ctl(c2));
  gemm_bdec16 u3 (.clk(clk), .mul(mul), .ctl(c3));
  gemm_bdec16 u4 (.clk(clk), .mul(mul), .ctl(c4));
  logic [43:0] a_d;
  wire [44:0] a1 = {a_d[43], a_d};
  wire [44:0] a2 = {a_d, 1'b0};
  // 5 slices of 9 bits each -> fanout = 9!
  wire [44:0] p0 = {{9{c4[16+0]}} ^ (({9{c4[0]}} & a1[44:36]) | ({9{c4[8+0]}} & a2[44:36])),
                    {9{c3[16+0]}} ^ (({9{c3[0]}} & a1[35:27]) | ({9{c3[8+0]}} & a2[35:27])),
                    {9{c2[16+0]}} ^ (({9{c2[0]}} & a1[26:18]) | ({9{c2[8+0]}} & a2[26:18])),
                    {9{c1[16+0]}} ^ (({9{c1[0]}} & a1[17:9])  | ({9{c1[8+0]}} & a2[17:9])),
                    {9{c0[16+0]}} ^ (({9{c0[0]}} & a1[8:0])   | ({9{c0[8+0]}} & a2[8:0]))};
  wire [44:0] p1 = {{9{c4[16+1]}} ^ (({9{c4[1]}} & a1[44:36]) | ({9{c4[8+1]}} & a2[44:36])),
                    {9{c3[16+1]}} ^ (({9{c3[1]}} & a1[35:27]) | ({9{c3[8+1]}} & a2[35:27])),
                    {9{c2[16+1]}} ^ (({9{c2[1]}} & a1[26:18]) | ({9{c2[8+1]}} & a2[26:18])),
                    {9{c1[16+1]}} ^ (({9{c1[1]}} & a1[17:9])  | ({9{c1[8+1]}} & a2[17:9])),
                    {9{c0[16+1]}} ^ (({9{c0[1]}} & a1[8:0])   | ({9{c0[8+1]}} & a2[8:0]))};
  wire [44:0] p2 = {{9{c4[16+2]}} ^ (({9{c4[2]}} & a1[44:36]) | ({9{c4[8+2]}} & a2[44:36])),
                    {9{c3[16+2]}} ^ (({9{c3[2]}} & a1[35:27]) | ({9{c3[8+2]}} & a2[35:27])),
                    {9{c2[16+2]}} ^ (({9{c2[2]}} & a1[26:18]) | ({9{c2[8+2]}} & a2[26:18])),
                    {9{c1[16+2]}} ^ (({9{c1[2]}} & a1[17:9])  | ({9{c1[8+2]}} & a2[17:9])),
                    {9{c0[16+2]}} ^ (({9{c0[2]}} & a1[8:0])   | ({9{c0[8+2]}} & a2[8:0]))};
  wire [44:0] p3 = {{9{c4[16+3]}} ^ (({9{c4[3]}} & a1[44:36]) | ({9{c4[8+3]}} & a2[44:36])),
                    {9{c3[16+3]}} ^ (({9{c3[3]}} & a1[35:27]) | ({9{c3[8+3]}} & a2[35:27])),
                    {9{c2[16+3]}} ^ (({9{c2[3]}} & a1[26:18]) | ({9{c2[8+3]}} & a2[26:18])),
                    {9{c1[16+3]}} ^ (({9{c1[3]}} & a1[17:9])  | ({9{c1[8+3]}} & a2[17:9])),
                    {9{c0[16+3]}} ^ (({9{c0[3]}} & a1[8:0])   | ({9{c0[8+3]}} & a2[8:0]))};
  wire [44:0] p4 = {{9{c4[16+4]}} ^ (({9{c4[4]}} & a1[44:36]) | ({9{c4[8+4]}} & a2[44:36])),
                    {9{c3[16+4]}} ^ (({9{c3[4]}} & a1[35:27]) | ({9{c3[8+4]}} & a2[35:27])),
                    {9{c2[16+4]}} ^ (({9{c2[4]}} & a1[26:18]) | ({9{c2[8+4]}} & a2[26:18])),
                    {9{c1[16+4]}} ^ (({9{c1[4]}} & a1[17:9])  | ({9{c1[8+4]}} & a2[17:9])),
                    {9{c0[16+4]}} ^ (({9{c0[4]}} & a1[8:0])   | ({9{c0[8+4]}} & a2[8:0]))};
  wire [44:0] p5 = {{9{c4[16+5]}} ^ (({9{c4[5]}} & a1[44:36]) | ({9{c4[8+5]}} & a2[44:36])),
                    {9{c3[16+5]}} ^ (({9{c3[5]}} & a1[35:27]) | ({9{c3[8+5]}} & a2[35:27])),
                    {9{c2[16+5]}} ^ (({9{c2[5]}} & a1[26:18]) | ({9{c2[8+5]}} & a2[26:18])),
                    {9{c1[16+5]}} ^ (({9{c1[5]}} & a1[17:9])  | ({9{c1[8+5]}} & a2[17:9])),
                    {9{c0[16+5]}} ^ (({9{c0[5]}} & a1[8:0])   | ({9{c0[8+5]}} & a2[8:0]))};
  wire [44:0] p6 = {{9{c4[16+6]}} ^ (({9{c4[6]}} & a1[44:36]) | ({9{c4[8+6]}} & a2[44:36])),
                    {9{c3[16+6]}} ^ (({9{c3[6]}} & a1[35:27]) | ({9{c3[8+6]}} & a2[35:27])),
                    {9{c2[16+6]}} ^ (({9{c2[6]}} & a1[26:18]) | ({9{c2[8+6]}} & a2[26:18])),
                    {9{c1[16+6]}} ^ (({9{c1[6]}} & a1[17:9])  | ({9{c1[8+6]}} & a2[17:9])),
                    {9{c0[16+6]}} ^ (({9{c0[6]}} & a1[8:0])   | ({9{c0[8+6]}} & a2[8:0]))};
  wire [44:0] p7 = {{9{c4[16+7]}} ^ (({9{c4[7]}} & a1[44:36]) | ({9{c4[8+7]}} & a2[44:36])),
                    {9{c3[16+7]}} ^ (({9{c3[7]}} & a1[35:27]) | ({9{c3[8+7]}} & a2[35:27])),
                    {9{c2[16+7]}} ^ (({9{c2[7]}} & a1[26:18]) | ({9{c2[8+7]}} & a2[26:18])),
                    {9{c1[16+7]}} ^ (({9{c1[7]}} & a1[17:9])  | ({9{c1[8+7]}} & a2[17:9])),
                    {9{c0[16+7]}} ^ (({9{c0[7]}} & a1[8:0])   | ({9{c0[8+7]}} & a2[8:0]))};
  wire [43:0] p8 = {{8{c4[24]}} & a_d[43:36], {9{c3[24]}} & a_d[35:27], {9{c2[24]}} & a_d[26:18], {9{c1[24]}} & a_d[17:9], {9{c0[24]}} & a_d[8:0]};
  wire [59:0] r0 = {12'd0, ~p0[44], p0[44], p0[44], p0[44:0]};
  wire [59:0] r1 = {11'd0, 1'b1, ~p1[44], p1[44:0], 1'b0, c0[16]};
  wire [59:0] r2 = {9'd0,  1'b1, ~p2[44], p2[44:0], 1'b0, c0[17], 2'd0};
  wire [59:0] r3 = {7'd0,  1'b1, ~p3[44], p3[44:0], 1'b0, c0[18], 4'd0};
  wire [59:0] r4 = {5'd0,  1'b1, ~p4[44], p4[44:0], 1'b0, c0[19], 6'd0};
  wire [59:0] r5 = {3'd0,  1'b1, ~p5[44], p5[44:0], 1'b0, c0[20], 8'd0};
  wire [59:0] r6 = {1'd0,  1'b1, ~p6[44], p6[44:0], 1'b0, c0[21], 10'd0};
  wire [59:0] r7 = {       ~p7[44], p7[44:0], 1'b0, c0[22], 12'd0};
  wire [59:0] r8 = {       p8[43:0], 1'b0, c0[23], 14'd0};
  wire [59:0] qa = r0 ^ r1; wire [59:0] v0_c = qa ^ r2; wire [59:0] v1_c = ((r0 & r1) | (qa & r2)) << 1;
  wire [59:0] qb = r3 ^ r4; wire [59:0] w0_c = qb ^ r5; wire [59:0] w1_c = ((r3 & r4) | (qb & r5)) << 1;
  wire [59:0] qc = r6 ^ r7; wire [59:0] x0_c = qc ^ r8; wire [59:0] x1_c = ((r6 & r7) | (qc & r8)) << 1;
  logic [49:0] v0_q; logic [49:0] v1_q;
  logic [51:0] w0_q; logic [51:0] w1_q;
  logic [49:0] x0_q; logic [48:0] x1_q;
  wire [59:0] vv0 = {9'd0, 1'b1, v0_q}; wire [59:0] vv1 = {9'd0, v1_q, 1'b0};
  wire [59:0] ww0 = {3'd0, 1'b1, w0_q, 4'd0}; wire [59:0] ww1 = {3'd0, w1_q, 5'd0};
  wire [59:0] xx0 = {x0_q, 10'd0}; wire [59:0] xx1 = {x1_q, 11'd0};
  wire [59:0] pa = vv0 ^ vv1; wire [59:0] a0 = pa ^ ww0; wire [59:0] a1c = ((vv0 & vv1) | (pa & ww0)) << 1;
  wire [59:0] pb = ww1 ^ xx0; wire [59:0] b0 = pb ^ xx1; wire [59:0] b1c = ((ww1 & xx0) | (pb & xx1)) << 1;
  logic [55:0] a0_q; logic [55:0] a1_q; logic [54:0] b0_q; logic [53:0] b1_q;
  wire [59:0] aa0 = {3'd0, 1'b1, a0_q}; wire [59:0] aa1 = {3'd0, a1_q, 1'b0};
  wire [59:0] bb0 = {b0_q, 5'd0}; wire [59:0] bb1 = {b1_q, 6'd0};
  wire [59:0] pc = aa0 ^ aa1; wire [59:0] k0 = pc ^ bb0; wire [59:0] k1 = ((aa0 & aa1) | (pc & bb0)) << 1;
  wire [59:0] pd = k0 ^ k1;   wire [59:0] s0 = pd ^ bb1; wire [59:0] s1 = ((k0 & k1)   | (pd & bb1)) << 1;
  always_ff @(posedge clk) begin
    a_d  <= a_q;
    v0_q <= v0_c[49:0]; v1_q <= v1_c[50:1];
    w0_q <= w0_c[55:4]; w1_q <= w1_c[56:5];
    x0_q <= x0_c[59:10]; x1_q <= x1_c[59:11];
    a0_q <= a0[55:0]; a1_q <= a1c[56:1];
    b0_q <= b0[59:5]; b1_q <= b1c[59:6];
    ps_q <= s0; pc_q <= s1;
  end
endmodule

// 5-stage 4+4+4 parallel CSel 60-bit CPA (< 345 ps).
// 10-stage 3+3 parallel CSel 6-bit/stage 60-bit CPA (254 ps!).
module gemm_sc_cpa (
  input  logic        clk,
  input  logic [59:0] ps_q, pc_q,
  output logic [59:0] p_q
);
  logic [5:0]  lo0; logic [11:0] lo1; logic [17:0] lo2; logic [23:0] lo3; logic [29:0] lo4;
  logic [35:0] lo5; logic [41:0] lo6; logic [47:0] lo7; logic [53:0] lo8;
  logic        cy0, cy1, cy2, cy3, cy4, cy5, cy6, cy7, cy8;
  logic [53:0] a0, b0; logic [47:0] a1, b1; logic [41:0] a2, b2; logic [35:0] a3, b3; logic [29:0] a4, b4;
  logic [23:0] a5, b5; logic [17:0] a6, b6; logic [11:0] a7, b7; logic [5:0]  a8, b8;
  wire [3:0] l0 = {1'b0, ps_q[2:0]} + {1'b0, pc_q[2:0]};
  wire [3:0] h00 = {1'b0, ps_q[5:3]} + {1'b0, pc_q[5:3]}; wire [3:0] h01 = {1'b0, ps_q[5:3]} + {1'b0, pc_q[5:3]} + 4'd1;
  wire [3:0] l1 = {1'b0, a0[2:0]} + {1'b0, b0[2:0]} + {3'd0, cy0};
  wire [3:0] h10 = {1'b0, a0[5:3]} + {1'b0, b0[5:3]}; wire [3:0] h11 = {1'b0, a0[5:3]} + {1'b0, b0[5:3]} + 4'd1;
  wire [3:0] l2 = {1'b0, a1[2:0]} + {1'b0, b1[2:0]} + {3'd0, cy1};
  wire [3:0] h20 = {1'b0, a1[5:3]} + {1'b0, b1[5:3]}; wire [3:0] h21 = {1'b0, a1[5:3]} + {1'b0, b1[5:3]} + 4'd1;
  wire [3:0] l3 = {1'b0, a2[2:0]} + {1'b0, b2[2:0]} + {3'd0, cy2};
  wire [3:0] h30 = {1'b0, a2[5:3]} + {1'b0, b2[5:3]}; wire [3:0] h31 = {1'b0, a2[5:3]} + {1'b0, b2[5:3]} + 4'd1;
  wire [3:0] l4 = {1'b0, a3[2:0]} + {1'b0, b3[2:0]} + {3'd0, cy3};
  wire [3:0] h40 = {1'b0, a3[5:3]} + {1'b0, b3[5:3]}; wire [3:0] h41 = {1'b0, a3[5:3]} + {1'b0, b3[5:3]} + 4'd1;
  wire [3:0] l5 = {1'b0, a4[2:0]} + {1'b0, b4[2:0]} + {3'd0, cy4};
  wire [3:0] h50 = {1'b0, a4[5:3]} + {1'b0, b4[5:3]}; wire [3:0] h51 = {1'b0, a4[5:3]} + {1'b0, b4[5:3]} + 4'd1;
  wire [3:0] l6 = {1'b0, a5[2:0]} + {1'b0, b5[2:0]} + {3'd0, cy5};
  wire [3:0] h60 = {1'b0, a5[5:3]} + {1'b0, b5[5:3]}; wire [3:0] h61 = {1'b0, a5[5:3]} + {1'b0, b5[5:3]} + 4'd1;
  wire [3:0] l7 = {1'b0, a6[2:0]} + {1'b0, b6[2:0]} + {3'd0, cy6};
  wire [3:0] h70 = {1'b0, a6[5:3]} + {1'b0, b6[5:3]}; wire [3:0] h71 = {1'b0, a6[5:3]} + {1'b0, b6[5:3]} + 4'd1;
  wire [3:0] l8 = {1'b0, a7[2:0]} + {1'b0, b7[2:0]} + {3'd0, cy7};
  wire [3:0] h80 = {1'b0, a7[5:3]} + {1'b0, b7[5:3]}; wire [3:0] h81 = {1'b0, a7[5:3]} + {1'b0, b7[5:3]} + 4'd1;
  wire [3:0] l9 = {1'b0, a8[2:0]} + {1'b0, b8[2:0]} + {3'd0, cy8};
  wire [2:0] h90 = a8[5:3] + b8[5:3]; wire [2:0] h91 = a8[5:3] + b8[5:3] + 3'd1;
  always_ff @(posedge clk) begin
    {cy0, lo0}        <= {l0[3] ? h01 : h00, l0[2:0]}; a0 <= ps_q[59:6]; b0 <= pc_q[59:6];
    {cy1, lo1[11:6]}  <= {l1[3] ? h11 : h10, l1[2:0]}; lo1[5:0]  <= lo0; a1 <= a0[53:6]; b1 <= b0[53:6];
    {cy2, lo2[17:12]} <= {l2[3] ? h21 : h20, l2[2:0]}; lo2[11:0] <= lo1; a2 <= a1[47:6]; b2 <= b1[47:6];
    {cy3, lo3[23:18]} <= {l3[3] ? h31 : h30, l3[2:0]}; lo3[17:0] <= lo2; a3 <= a2[41:6]; b3 <= b2[41:6];
    {cy4, lo4[29:24]} <= {l4[3] ? h41 : h40, l4[2:0]}; lo4[23:0] <= lo3; a4 <= a3[35:6]; b4 <= b3[35:6];
    {cy5, lo5[35:30]} <= {l5[3] ? h51 : h50, l5[2:0]}; lo5[29:0] <= lo4; a5 <= a4[29:6]; b5 <= b4[29:6];
    {cy6, lo6[41:36]} <= {l6[3] ? h61 : h60, l6[2:0]}; lo6[35:0] <= lo5; a6 <= a5[23:6]; b6 <= b5[23:6];
    {cy7, lo7[47:42]} <= {l7[3] ? h71 : h70, l7[2:0]}; lo7[41:0] <= lo6; a7 <= a6[17:6]; b7 <= b6[17:6];
    {cy8, lo8[53:48]} <= {l8[3] ? h81 : h80, l8[2:0]}; lo8[47:0] <= lo7; a8 <= a7[11:6]; b8 <= b7[11:6];
    p_q               <= {l9[3] ? h91 : h90, l9[2:0], lo8};
  end
endmodule

// 6-stage scale tail: 2-stage barrel shift + 2-stage 10+11 CSel round+zp + registered cmp + clamp mux (< 330 ps).
// 8-stage scale tail: 4-stage barrel shift (4 gemm_reg leaves) + 2-stage 3+3+4 CSel round+zp + cmp + clamp (< 240 ps!).
// 10-stage scale tail: 4s barrel shift (4 gemm_reg) + 4s 6-bit 3+3 CSel round+zp + cmp + clamp (< 255 ps!).
module gemm_sc_tail (
  input  logic        clk,
  input  logic [59:0] p_q,
  input  logic [5:0]  shift,
  input  logic [15:0] zp, lo, hi,
  output logic [15:0] y
);
  logic [5:0] sh0, sh1, sh2, sh3;
  gemm_reg #(.W(6), .RST_EN(0)) r_sh0 (.clk(clk), .rst(1'b0), .d(shift), .q(sh0));
  gemm_reg #(.W(6), .RST_EN(0)) r_sh1 (.clk(clk), .rst(1'b0), .d(shift), .q(sh1));
  gemm_reg #(.W(6), .RST_EN(0)) r_sh2 (.clk(clk), .rst(1'b0), .d(shift), .q(sh2));
  gemm_reg #(.W(6), .RST_EN(0)) r_sh3 (.clk(clk), .rst(1'b0), .d(shift), .q(sh3));
  logic [15:0] zp_q, lo_q, hi_q;
  logic [60:0] q_s0, q_s1, q_s2, q_f;
  wire [60:0] p_ext = {p_q, 1'b0};
  wire [60:0] qs0_w = {
    sh3[5] ? {15{p_ext[60]}} : p_ext[60:46],
    sh2[5] ? {15{p_ext[60]}} : p_ext[45:31],
    sh1[5] ? {{2{p_ext[60]}}, p_ext[60:48]} : p_ext[30:16],
    sh0[5] ? p_ext[47:32] : p_ext[15:0]
  };
  wire [60:0] qs1_w;
  assign qs1_w[15:0]  = (sh0[4:3] == 2'd0) ? q_s0[15:0]  : (sh0[4:3] == 2'd1) ? q_s0[23:8]  : (sh0[4:3] == 2'd2) ? q_s0[31:16] : q_s0[39:24];
  assign qs1_w[30:16] = (sh1[4:3] == 2'd0) ? q_s0[30:16] : (sh1[4:3] == 2'd1) ? q_s0[38:24] : (sh1[4:3] == 2'd2) ? q_s0[46:32] : q_s0[54:40];
  assign qs1_w[45:31] = (sh2[4:3] == 2'd0) ? q_s0[45:31] : (sh2[4:3] == 2'd1) ? q_s0[53:39] : (sh2[4:3] == 2'd2) ? {{1{q_s0[60]}}, q_s0[60:47]} : {{9{q_s0[60]}}, q_s0[60:55]};
  assign qs1_w[60:46] = (sh3[4:3] == 2'd0) ? q_s0[60:46] : (sh3[4:3] == 2'd1) ? {{8{q_s0[60]}}, q_s0[60:54]} : {15{q_s0[60]}};
  wire [60:0] qs2_w = {
    sh3[2] ? {{4{q_s1[60]}}, q_s1[60:50]} : q_s1[60:46],
    sh2[2] ? q_s1[49:35] : q_s1[45:31],
    sh1[2] ? q_s1[34:20] : q_s1[30:16],
    sh0[2] ? q_s1[19:4]  : q_s1[15:0]
  };
  wire [60:0] qf_w;
  assign qf_w[15:0]  = (sh0[1:0] == 2'd0) ? q_s2[15:0]  : (sh0[1:0] == 2'd1) ? q_s2[16:1]  : (sh0[1:0] == 2'd2) ? q_s2[17:2]  : q_s2[18:3];
  assign qf_w[30:16] = (sh1[1:0] == 2'd0) ? q_s2[30:16] : (sh1[1:0] == 2'd1) ? q_s2[31:17] : (sh1[1:0] == 2'd2) ? q_s2[32:18] : q_s2[33:19];
  assign qf_w[45:31] = (sh2[1:0] == 2'd0) ? q_s2[45:31] : (sh2[1:0] == 2'd1) ? q_s2[46:32] : (sh2[1:0] == 2'd2) ? q_s2[47:33] : q_s2[48:34];
  assign qf_w[60:46] = (sh3[1:0] == 2'd0) ? q_s2[60:46] : (sh3[1:0] == 2'd1) ? {q_s2[60], q_s2[60:47]} : (sh3[1:0] == 2'd2) ? {{2{q_s2[60]}}, q_s2[60:48]} : {{3{q_s2[60]}}, q_s2[60:49]};

  // 6-stage 2+2 CSel 4-bit/stage (4+4+4+4+4+1 = 21b) round+zp adder (<= 225 ps!)
  logic [5:0]  fit_grp;
  logic        neg_q;
  logic [6:0]  fit_sr, neg_sr;
  logic [3:0]  lt_eq_q, lt_lt_q, gt_eq_q, gt_gt_q;
  logic        t_hi_nz_q, t_sign_q;
  logic [15:0] t16_d1;
  logic [3:0]  ra0; logic [7:0] ra1; logic [11:0] ra2; logic [15:0] ra3; logic [19:0] ra4;
  logic        rc0, rc1, rc2, rc3, rc4;
  logic [16:0] rh0; logic [12:0] rh1; logic [8:0] rh2; logic [4:0] rh3; logic rh4;
  logic [11:0] zh0; logic [7:0]  zh1; logic [3:0] zh2;
  logic [20:0] t_q;
  wire [20:0] r_half = {{2{q_f[19]}}, q_f[19:1]};
  // Stage 0: bits 3..0 (2+2 CSel)
  wire [2:0] s0_l = {1'b0, r_half[1:0]} + {1'b0, zp_q[1:0]} + {2'd0, q_f[0]};
  wire [2:0] s0_h0 = {1'b0, r_half[3:2]} + {1'b0, zp_q[3:2]}; wire [2:0] s0_h1 = {1'b0, r_half[3:2]} + {1'b0, zp_q[3:2]} + 3'd1;
  // Stage 1: bits 7..4
  wire [2:0] s1_l = {1'b0, rh0[1:0]} + {1'b0, zh0[1:0]} + {2'd0, rc0};
  wire [2:0] s1_h0 = {1'b0, rh0[3:2]} + {1'b0, zh0[3:2]}; wire [2:0] s1_h1 = {1'b0, rh0[3:2]} + {1'b0, zh0[3:2]} + 3'd1;
  // Stage 2: bits 11..8
  wire [2:0] s2_l = {1'b0, rh1[1:0]} + {1'b0, zh1[1:0]} + {2'd0, rc1};
  wire [2:0] s2_h0 = {1'b0, rh1[3:2]} + {1'b0, zh1[3:2]}; wire [2:0] s2_h1 = {1'b0, rh1[3:2]} + {1'b0, zh1[3:2]} + 3'd1;
  // Stage 3: bits 15..12
  wire [2:0] s3_l = {1'b0, rh2[1:0]} + {1'b0, zh2[1:0]} + {2'd0, rc2};
  wire [2:0] s3_h0 = {1'b0, rh2[3:2]} + {1'b0, zh2[3:2]}; wire [2:0] s3_h1 = {1'b0, rh2[3:2]} + {1'b0, zh2[3:2]} + 3'd1;
  // Stage 4: bits 19..16 (zp bits 19..16 are 0 -> pure 4-bit incrementer!)
  wire [4:0] s4_sum = {1'b0, rh3[3:0]} + {4'd0, rc3};
  // Stage 5: bit 20
  wire       s5_sum = rh4 ^ rc4;

  logic        lt_lo_q, gt_hi_q;
  logic [15:0] t16_q;
  wire t_hi_nz = |t_q[19:16];
  wire [3:0] lt_eq = {t_q[15:12]==lo_q[15:12], t_q[11:8]==lo_q[11:8], t_q[7:4]==lo_q[7:4], t_q[3:0]==lo_q[3:0]};
  wire [3:0] lt_lt = {t_q[15:12]< lo_q[15:12], t_q[11:8]< lo_q[11:8], t_q[7:4]< lo_q[7:4], t_q[3:0]< lo_q[3:0]};
  wire [3:0] gt_eq = {t_q[15:12]==hi_q[15:12], t_q[11:8]==hi_q[11:8], t_q[7:4]==hi_q[7:4], t_q[3:0]==hi_q[3:0]};
  wire [3:0] gt_gt = {t_q[15:12]> hi_q[15:12], t_q[11:8]> hi_q[11:8], t_q[7:4]> hi_q[7:4], t_q[3:0]> hi_q[3:0]};
  wire lt_lo = t_sign_q | (~t_hi_nz_q & (lt_lt_q[3] | (lt_eq_q[3] & (lt_lt_q[2] | (lt_eq_q[2] & (lt_lt_q[1] | (lt_eq_q[1] & lt_lt_q[0])))))));
  wire gt_hi = ~t_sign_q & (t_hi_nz_q | gt_gt_q[3] | (gt_eq_q[3] & (gt_gt_q[2] | (gt_eq_q[2] & (gt_gt_q[1] | (gt_eq_q[1] & gt_gt_q[0]))))));
  always_ff @(posedge clk) begin
    zp_q  <= zp; lo_q <= lo; hi_q <= hi;
    q_s0  <= qs0_w;
    q_s1  <= qs1_w;
    q_s2  <= qs2_w;
    q_f   <= qf_w;
    fit_grp[0] <= (q_f[26:19] == {8{q_f[19]}});
    fit_grp[1] <= (q_f[33:27] == {7{q_f[19]}});
    fit_grp[2] <= (q_f[40:34] == {7{q_f[19]}});
    fit_grp[3] <= (q_f[47:41] == {7{q_f[19]}});
    fit_grp[4] <= (q_f[54:48] == {7{q_f[19]}});
    fit_grp[5] <= (q_f[60:55] == {6{q_f[19]}});
    neg_q   <= q_f[60];
    {rc0, ra0}        <= {s0_l[2] ? s0_h1 : s0_h0, s0_l[1:0]}; rh0 <= r_half[20:4]; zh0 <= zp_q[15:4];
    {rc1, ra1[7:4]}   <= {s1_l[2] ? s1_h1 : s1_h0, s1_l[1:0]}; ra1[3:0]  <= ra0; rh1 <= rh0[16:4]; zh1 <= zh0[11:4];
    {rc2, ra2[11:8]}  <= {s2_l[2] ? s2_h1 : s2_h0, s2_l[1:0]}; ra2[7:0]  <= ra1; rh2 <= rh1[12:4]; zh2 <= zh1[7:4];
    {rc3, ra3[15:12]} <= {s3_l[2] ? s3_h1 : s3_h0, s3_l[1:0]}; ra3[11:0] <= ra2; rh3 <= rh2[8:4];
    {rc4, ra4[19:16]} <= s4_sum;                               ra4[15:0] <= ra3; rh4 <= rh3[4];
    t_q               <= {s5_sum, ra4};
    fit_sr            <= {fit_sr[5:0], &fit_grp};
    neg_sr            <= {neg_sr[5:0], neg_q};
    lt_eq_q   <= lt_eq; lt_lt_q <= lt_lt; gt_eq_q <= gt_eq; gt_gt_q <= gt_gt;
    t_hi_nz_q <= t_hi_nz; t_sign_q <= t_q[20];
    t16_d1    <= t_q[15:0];
    lt_lo_q   <= lt_lo;
    gt_hi_q   <= gt_hi;
    t16_q     <= t16_d1;
    if (~fit_sr[6])   y <= neg_sr[6] ? lo_q : hi_q;
    else if (lt_lo_q) y <= lo_q;
    else if (gt_hi_q) y <= hi_q;
    else              y <= t16_q;
  end
endmodule

// Wiring wrapper for 18-stage factored output stage (zero own logic, all boundaries registered).
module gemm_scale_n3 (
  input  logic        clk,
  input  logic [47:0] d0, d1,
  input  logic        sel,
  input  logic [15:0] mul,
  input  logic [5:0]  shift,
  input  logic [15:0] zp, lo, hi,
  output logic [15:0] y
);
  logic [43:0] a_q;
  logic [59:0] ps_q, pc_q, p_q;
  gemm_sc_head u_h (.clk(clk), .d0(d0), .d1(d1), .sel(sel), .a_q(a_q));
  gemm_sc_mul  u_m (.clk(clk), .a_q(a_q), .mul(mul), .ps_q(ps_q), .pc_q(pc_q));
  gemm_sc_cpa  u_c (.clk(clk), .ps_q(ps_q), .pc_q(pc_q), .p_q(p_q));
  gemm_sc_tail u_t (.clk(clk), .p_q(p_q), .shift(shift), .zp(zp), .lo(lo), .hi(hi), .y(y));
endmodule


// Factored vector/drain counter leaf (all outputs registered -> caps st_tile/st_drain fanout in gemm top to <= 4!)
module gemm_rv_dcnt #(parameter int VW = 10, parameter int DRAIN = 209) (
  input  logic            clk,
  input  logic            st_tile,
  input  logic            st_drain,
  input  logic            cnt_is1,
  input  logic            cnt_is2,
  input  logic [VW-1:0]   cnt_m2,
  input  logic [15-VW:0]  vbase_hi,
  output logic [VW-1:0]   rv,
  output logic            rv_last,
  output logic            dcnt_z,
  output logic [15:0]     x_addr_vec
);
  logic [4:0] dcnt_lo, dcnt_hi;
  logic       dcnt_lo_is0, dcnt_lo_is1, dcnt_hi_is0;

  if (VW > 5) begin : g_rv_sp
    logic rv_lo_max;
    always_ff @(posedge clk) begin
      if (st_tile) begin
        rv        <= VW'(1);
        rv_lo_max <= 1'b0;
      end else if (st_drain) begin
        rv        <= '0;
        rv_lo_max <= 1'b0;
      end else begin
        rv[4:0]   <= rv[4:0] + 5'd1;
        rv_lo_max <= (rv[4:0] == 5'd30);
        if (rv_lo_max) rv[VW-1:5] <= rv[VW-1:5] + (VW-5)'(1);
      end
    end
  end else begin : g_rv_n
    always_ff @(posedge clk) begin
      rv <= st_tile ? VW'(1) : (st_drain ? '0 : (rv + VW'(1)));
    end
  end

  always_ff @(posedge clk) begin
    rv_last    <= st_tile ? cnt_is2 : (st_drain ? cnt_is1 : (rv == cnt_m2));
    x_addr_vec <= {vbase_hi, st_tile ? VW'(0) : rv};
    if (st_drain) begin
      dcnt_lo     <= dcnt_lo - 5'd1;
      dcnt_lo_is0 <= (dcnt_lo == 5'd1);
      dcnt_lo_is1 <= (dcnt_lo == 5'd2);
      if (dcnt_lo_is0) begin
        dcnt_hi     <= dcnt_hi - 5'd1;
        dcnt_hi_is0 <= (dcnt_hi == 5'd1);
      end
      dcnt_z <= dcnt_hi_is0 & dcnt_lo_is1;
    end else begin
      dcnt_lo     <= 5'(DRAIN & 31);
      dcnt_hi     <= 5'(DRAIN >> 5);
      dcnt_lo_is0 <= ((DRAIN & 31) == 0);
      dcnt_lo_is1 <= ((DRAIN & 31) == 1);
      dcnt_hi_is0 <= ((DRAIN >> 5) == 0);
      dcnt_z      <= 1'b0;
    end
  end
endmodule

// Factored accumulate-control delay line (pure shift register, removes 300 flops from gemm top)
module gemm_actl #(parameter int DL = 26, parameter int VW = 10) (
  input  logic          clk,
  input  logic          x_rd,
  input  logic [4:0]    x_seg,
  input  logic [VW-1:0] x_vec_lo,
  output logic          a_rd,
  output logic          a_first,
  output logic [VW-1:0] a_v
);
  logic [(DL-1)*(VW+2)-1:0] sh;
  always_ff @(posedge clk) begin
    sh <= {sh[(DL-2)*(VW+2)-1:0], x_rd, (x_seg == 5'd0), x_vec_lo};
  end
  assign a_rd    = sh[(DL-1)*(VW+2)-1];
  assign a_first = sh[(DL-1)*(VW+2)-2];
  assign a_v     = sh[(DL-1)*(VW+2)-3 -: VW];
endmodule
