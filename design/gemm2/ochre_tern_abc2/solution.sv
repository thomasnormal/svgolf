// gemm2, ochre-tern directreq: built on the ochre-tern writeearly entry and tasks/gemm2/reference/fip.sv; this entry's
// changes are the unsigned 17x17 offset-encoded cell product, two-row-block result-ring batching, and direct scored-point
// result-write requests from M_RFL. The declaration also uses par's allowed ABC script. Assistance: OpenAI Codex CLI.
//
// sum_j w[j] x[j] = sum_t (w[2t] + x[2t+1]) (w[2t+1] + x[2t]) - sum_t w[2t] w[2t+1] - sum_t x[2t] x[2t+1]:
// a row of the array has E/2 multipliers; the weight term is computed once per loaded tile row by one shared unit
// and kept in the row (double-buffered like the weights), the activation term once per segment, and it travels down
// the rows with the segment. The rest is the classical array's machine.
//
// T = E: a weight tile is E x E, one tile row per memory beat. Per job, in chunks of at most 2 E vectors: the chunk's
// activations are read from the memory into the activation buffer (one burst); then row block by row block, every
// tile of the block is loaded into the cells' shadow registers (one burst per tile, a tile is E/2^LGR whole rows)
// while the previous tile computes, the chunk's vectors are read from the buffer, one segment a cycle, and stream
// through the array once per tile, the sums accumulate in the row memories; after the block's last tile the sums are
// read out through the output stage into the staging ring, and the ring's whole rows are written to the memory (one
// burst). After the job's last write (and a last part row, padded), job_done. One burst at a time: the tile loader
// asks for the port only while the array computes, and the chunk's reads and the results' writes only when the loader
// is idle. The memory buffers nothing: every read beat is taken and every write slot filled as it comes.
//
// The data layout (the declaration's `data`): chunk by chunk of 2 E vectors, in a chunk row block by row block, in a
// block vector by vector, E entries a beat: (b//(2e))*2e*n + (i//e)*e*m + (b%(2e))*e + i%e with m = min(2e, batch -
// (b//(2e))*2e) the chunk's vectors. A chunk's activations are one run of rows; its results come out in that order.
module gemm2 #(parameter int LGE = 2, parameter int LGR = 0, parameter int LAT = 3) (
  input  logic                   clk, rst,
  input  logic                   job_valid,
  input  gemm2_pkg::job_t        job,
  output logic                   job_ready,
  output logic                   job_done,
  output logic                   rq_valid,
  output gemm2_pkg::rq_t         rq,
  input  logic                   rq_ready,
  input  logic                   rd_valid,
  input  logic [16*(1<<LGE)-1:0] rd_data,
  output logic                   rd_ready,
  output logic                   wd_valid,
  output logic [16*(1<<LGE)-1:0] wd_data,
  input  logic                   wd_ready
);
  localparam int E = 1 << LGE;
  localparam int R = 1 << LGR;
  localparam int MEMW = 16 * E;
  localparam int VW = LGE + 2;                       // a vector index inside a chunk (the row memories hold 4 E)
  localparam int LGC = 1;                            // a chunk is 2^LGC E vectors
  localparam int C = E << LGC;
  localparam int AW = (LGE + LGC + 5 > 10) ? LGE + LGC + 5 : 10;   // the activation buffer's address
  localparam int RW = (C + R > 512) ? 10 : 9;        // the ring's address: a row block's results and a part row
  localparam int DL = E / 2 + 4;                      // from a buffer read to row 0's accumulator read
  localparam int DRAIN = 3 * (E / 2) + 6;              // from a block's last buffer read to its read-out
  localparam int SW = 33 + LGE;                      // the sums inside the array, modulo 2^SW
  localparam int TS = LGE / 2;                       // the register stages of a correction's adder tree

  // ---- the job
  logic [2:0]  lgq;                                  // log2 (N / E)
  logic [4:0]  nbm;                                  // N / E - 1
  logic [15:0] rem, vbase;
  logic [15:0] mul, zp, lo, hi;
  logic [5:0]  shift;
  logic [VW:0] cnt;                                  // vectors in this chunk, 1 .. C
  logic [AW-1:0] abase;                              // the buffer's first word of this tile's column block

  // ---- the main sequence
  typedef enum logic [3:0] {M_IDLE, M_AREQ, M_ARX, M_TILE, M_RUN, M_DRAIN, M_RO, M_RFL, M_WREQ, M_WTX, M_DONE}
    mstate_t;
  mstate_t     ms;
  logic [4:0]  rr, cc;                               // the tile: row block, column block
  logic [VW:0] rv;                                   // the vector being read
  logic [15:0] dcnt;                                 // drain counter
  logic [31:0] arow;                                 // the activations' next row (the chunk's first)
  logic [31:0] wrow;                                 // the results' next row to write
  logic [AW:0] aidx;                                 // the fetch: the beat's index in the chunk's run of rows
  logic [AW:0] aend;                                 // the fetch: the chunk's beats (the rest of its last row is dropped)
  logic        pad_go;                             // the job's last part row is due (one more burst, padded)
  logic [31:0] wcount;                               // the rows of the next write burst

  // ---- registers that drive the children
  logic            swap0, swap;                      // the swap tag, and the same one cycle later (the buffer's read)
  logic [E-1:0]    ld;
  logic [MEMW-1:0] wbeat;
  logic [DL*(VW+2)-1:0] actl;                        // the accumulate control on its way to row 0
  logic            r_rd;
  logic [VW-1:0]   r_v;
  logic [5:0]      t_valid;                          // read-out pipeline: valid
  logic [AW-1:0]   ab_addr;
  logic            ab_rd, ab_wr;
  logic [MEMW-1:0] ab_wd;

  // ---- the staging ring of the results
  logic [RW-1:0]   sp_w, sp_r;                       // its write and read pointers
  logic [RW:0]     occ;                              // its words: written by the read-out, not yet sent
  logic [RW-1:0]   rb_addr;
  logic            rb_rd, rb_wr;
  logic [31:0]     wleft;                            // beats of the write burst not yet read from the ring
  logic [31:0]     sleft;                            // slots of the write burst not yet filled
  logic [2:0]      qn;                               // the send queue: words held (wd_data, q1, q2, q3)
  logic [MEMW-1:0] q1, q2, q3;
  logic [1:0]      inflt;                            // ring reads issued whose word is not in the queue yet
  logic            cap;                              // the ring's word is on rb_q now: into the queue at this edge

  // ---- the weight loader
  typedef enum logic [1:0] {L_IDLE, L_REQ, L_RX} lstate_t;
  lstate_t     ls;
  logic [10:0] tiles;                                // tiles of this chunk not yet requested
  logic [4:0]  lr, lc;
  logic [LGE:0] li;
  logic        sh_full;
  logic [15:0] wave;                                 // cycles until the last swap has passed every cell
  logic        ld_ok;                                // the main sequence leaves the port to the loader

  logic [E/2-1:0]  sk_swap;
  logic [SW-1:0]   sk_cx, cw_d;
  logic [E*(TS+1)-1:0] ldd;                          // the load strobes, delayed as the weight correction is
  logic [MEMW-1:0] sk_x, ya, x_data, rb_q;

  gemm2_abuf #(.LGE(LGE), .LGC(LGC)) abuf (.clk(clk), .addr(ab_addr), .wd(ab_wd), .rd(ab_rd), .wr(ab_wr), .q(x_data));
  gemm2_rbuf #(.LGE(LGE), .RW(RW)) rbuf (.clk(clk), .addr(rb_addr), .wd(ya), .rd(rb_rd), .wr(rb_wr), .q(rb_q));
  gemm_skewp #(.LGE(LGE)) skew (.clk(clk), .swap(swap), .x(x_data), .swap_o(sk_swap), .x_o(sk_x), .cx(sk_cx));
  gemm_wcorr #(.LGE(LGE)) wcorr (.clk(clk), .w(wbeat), .ncw(cw_d));
  gemm_arrayf #(.LGE(LGE)) array (
    .clk(clk), .ld(ld), .w_d(wbeat), .cld(ldd[E*TS +: E]), .cw_d(cw_d), .swap(sk_swap), .x(sk_x), .cx(sk_cx),
    .a_rd(actl[DL*(VW+2)-1]), .a_first(actl[DL*(VW+2)-2]), .a_v(actl[DL*(VW+2)-3 -: VW]),
    .r_rd(r_rd), .r_v(r_v), .mul(mul), .shift(shift), .zp(zp), .lo(lo), .hi(hi), .y(ya));

  logic        start_pass, rd_take, wd_take, port_idle, push, pop, issue;
  logic [2:0]  qn_n;
  assign rd_take    = rd_valid & rd_ready;
  assign wd_take    = wd_valid & wd_ready;
  assign start_pass = (ms == M_TILE) & sh_full & ~ab_rd;   // one idle cycle between passes (the row memories)
  assign ld_ok      = (ms == M_TILE) | (ms == M_RUN) | (ms == M_DRAIN) | (ms == M_RO) | (ms == M_RFL);
  assign port_idle  = (ls == L_IDLE) & ~rq_valid;
  // the send queue: a word leaves with each filled slot, the ring's word arrives a cycle after its read
  assign pop   = wd_take;
  assign push  = cap;
  assign qn_n  = qn + {2'd0, push} - {2'd0, pop};
  // a ring read only when its word will have a place: the queue after this edge, the reads still on their way
  assign issue = (wleft != 32'd0) & ({1'b0, qn_n} + {2'd0, inflt} - {3'd0, cap} <= 4'd3) & ~t_valid[4];

  always_ff @(posedge clk) begin
    // the accumulate control's delay line and the read-out pipeline
    actl    <= {actl[(DL-1)*(VW+2)-1:0], ((ms == M_RUN) | start_pass), (cc == 5'd0), (start_pass ? VW'(0) : rv[VW-1:0])};
    t_valid <= {t_valid[4:0], r_rd};
    swap    <= swap0;
    if (rd_take) wbeat <= rd_data;
    ldd <= rst ? '0 : (E*(TS+1))'({ldd, ld});
    ab_wd   <= rd_data;

    if (rst) begin
      ms        <= M_IDLE;
      job_ready <= 1'b0;
      job_done  <= 1'b0;
      swap0     <= 1'b0;
      ab_rd     <= 1'b0;
      ab_wr     <= 1'b0;
      r_rd      <= 1'b0;
      t_valid   <= 6'd0;
      ls        <= L_IDLE;
      rq_valid  <= 1'b0;
      rd_ready  <= 1'b0;
      wd_valid  <= 1'b0;
      ld        <= '0;
      tiles     <= 11'd0;
      sh_full   <= 1'b0;
      wave      <= 16'd0;
      rq        <= '0;
      rb_rd     <= 1'b0;
      rb_wr     <= 1'b0;
      cap       <= 1'b0;
      qn        <= 3'd0;
      inflt     <= 2'd0;
      wleft     <= 32'd0;
      sleft     <= 32'd0;
      occ       <= '0;
      sp_w      <= '0;
      sp_r      <= '0;
    end else begin
      swap0    <= 1'b0;
      ab_rd    <= 1'b0;
      ab_wr    <= 1'b0;
      r_rd     <= 1'b0;
      job_done <= 1'b0;
      if (wave != 16'd0) wave <= wave - 16'd1;

      // ---- the staging ring: the read-out's words in (written at the edge that ends the cycle in which the
      // output stage holds one: t_valid[5]), the write burst's words out (read ahead of the slots into a queue of four
      // words, wd_data first: a read's word is on rb_q a cycle after it, and into the queue at the next edge)
      rb_wr   <= t_valid[4];
      rb_rd   <= issue;
      rb_addr <= t_valid[4] ? sp_w + RW'(t_valid[5]) : sp_r;
      if (t_valid[5]) begin
        sp_w <= sp_w + 1'b1;
        occ  <= occ + 1'b1;
      end
      cap   <= rb_rd;
      inflt <= inflt + {1'b0, issue} - {1'b0, cap};
      if (issue) begin
        sp_r  <= sp_r + 1'b1;
        wleft <= wleft - 32'd1;
      end
      if (pop) begin
        wd_data <= (push && qn == 3'd1) ? rb_q : q1;
        q1      <= (push && qn == 3'd2) ? rb_q : q2;
        q2      <= (push && qn == 3'd3) ? rb_q : q3;
        if (push && qn == 3'd4) q3 <= rb_q;
      end else if (push) begin
        if (qn == 3'd0) wd_data <= rb_q;
        if (qn == 3'd1) q1 <= rb_q;
        if (qn == 3'd2) q2 <= rb_q;
        if (qn == 3'd3) q3 <= rb_q;
      end
      qn <= qn_n;
      if (pop) sleft <= sleft - 32'd1;

      case (ms)
        M_IDLE: begin
          if (job_valid & job_ready) begin
            job_ready <= 1'b0;
            lgq   <= 3'(job.lgn - 4'(LGE));
            nbm   <= 5'((6'd1 << 3'(job.lgn - 4'(LGE))) - 6'd1);
            rem   <= job.batch;
            vbase <= 16'd0;
            mul   <= job.mul;
            shift <= job.shift;
            zp    <= job.zp;
            lo    <= job.lo;
            hi    <= job.hi;
            cnt   <= (job.batch > 16'(C)) ? (VW+1)'(C) : job.batch[VW:0];
            arow  <= 32'd0;
            wrow  <= 32'd0;
            sp_w  <= '0;
            sp_r  <= '0;
            pad_go <= 1'b0;
            ms    <= M_AREQ;
          end else
            job_ready <= 1'b1;
        end
        M_AREQ: begin                                // the chunk's activations: one burst of whole rows
          if (~rq_valid) begin
            rq_valid  <= 1'b1;
            rq.write  <= 1'b0;
            rq.region <= 2'd1;
            rq.row    <= arow;
            rq.count  <= ((32'(cnt) << lgq) + 32'(R - 1)) >> LGR;
            aidx      <= '0;
            aend      <= (AW+1)'(32'(cnt) << lgq);
          end else if (rq_ready) begin
            rq_valid  <= 1'b0;
            rd_ready  <= 1'b1;
            arow      <= arow + rq.count;
            ms        <= M_ARX;
          end
        end
        M_ARX: begin                                 // every beat taken as it comes; the last row's tail dropped
          if (rd_take) begin
            ab_wr   <= aidx < aend;
            ab_addr <= aidx[AW-1:0];
            aidx    <= aidx + 1'b1;
            if (aidx + 1'b1 == (AW+1)'(32'(rq.count) << LGR)) begin
              rd_ready <= 1'b0;
              ms       <= M_TILE;
              rr       <= 5'd0;
              cc       <= 5'd0;
              abase    <= '0;
              tiles    <= 11'((12'd1 << lgq) << lgq);
              lr       <= 5'd0;
              lc       <= 5'd0;
            end
          end
        end
        M_TILE: begin
          if (start_pass) begin                      // the tile is in the shadow registers: start its pass
            swap0   <= 1'b1;
            sh_full <= 1'b0;
            wave    <= 16'(E / 2);
            ab_rd   <= 1'b1;
            ab_addr <= abase;
            rv      <= (VW+1)'(1);
            ms      <= (cnt == (VW+1)'(1)) ? ((cc == nbm) ? M_DRAIN : M_TILE) : M_RUN;
            if (cnt == (VW+1)'(1)) begin
              cc    <= (cc == nbm) ? 5'd0 : cc + 5'd1;
              abase <= (cc == nbm) ? '0 : abase + AW'(cnt);
            end
            dcnt    <= 16'(DRAIN);
          end
        end
        M_RUN: begin
          ab_rd   <= 1'b1;
          ab_addr <= abase + AW'(rv);
          rv      <= rv + 1'b1;
          dcnt    <= 16'(DRAIN);
          if (rv + 1'b1 == cnt) begin
            cc    <= (cc == nbm) ? 5'd0 : cc + 5'd1;
            abase <= (cc == nbm) ? '0 : abase + AW'(cnt);
            ms    <= (cc == nbm) ? M_DRAIN : M_TILE;
          end
        end
        M_DRAIN: begin                               // the block's last sums are on their way to the row memories
          dcnt <= dcnt - 16'd1;
          rv   <= '0;
          if (dcnt == 16'd0) ms <= M_RO;
        end
        M_RO: begin                                  // the block's sums through the output stage into the ring
          r_rd <= 1'b1;
          r_v  <= rv[VW-1:0];
          rv   <= rv + 1'b1;
          if (rv + 1'b1 == cnt) ms <= M_RFL;
        end
        M_RFL: begin                                 // the ring has the block's results; the loader is done
          if (~r_rd & (t_valid == 6'd0) & port_idle & (sh_full | tiles == 11'd0)) begin
            if (((cnt == (VW+1)'(C)) && ((occ >= (RW+1)'(2*C)) || (rr == nbm))) ||
                ((cnt != (VW+1)'(C)) && ((occ >> LGR) != '0 || pad_go))) begin
              // the ring's whole rows (after the job's last block, its last part row: one row, its tail whatever the
              // ring holds); their words are read from the ring from now on, the request goes when the first is in
              // the queue
              wcount <= pad_go ? 32'd1 : 32'(occ >> LGR);
              wleft  <= pad_go ? 32'(R) : 32'(occ >> LGR) << LGR;
              occ    <= pad_go ? '0 : occ - ((occ >> LGR) << LGR);
              if (cnt == (VW+1)'(C) && LAT >= 35) begin
                rq_valid  <= 1'b1;
                rq.write  <= 1'b1;
                rq.region <= 2'd2;
                rq.row    <= wrow;
                rq.count  <= pad_go ? 32'd1 : 32'(occ >> LGR);
              end
              ms     <= M_WREQ;
            end else
              ms <= M_WTX;                           // no whole row yet: on to the next block
          end
        end
        M_WREQ: begin                                  // at the scored LAT=35 point, complete chunks request writes before ring data arrives
          if (~rq_valid) begin
            if ((cnt == (VW+1)'(C) && LAT >= 35) || (qn != 3'd0)) begin
              rq_valid  <= 1'b1;
              rq.write  <= 1'b1;
              rq.region <= 2'd2;
              rq.row    <= wrow;
              rq.count  <= wcount;
            end
          end else if (rq_ready) begin               // the burst is under way: its slots from the queue
            rq_valid <= 1'b0;
            wrow     <= wrow + wcount;
            sleft    <= wcount << LGR;
            ms       <= M_WTX;
          end
        end
        M_WTX: begin                                 // the slots, filled as they come; then the next block or chunk
          if (sleft == 32'd0 || (sleft == 32'd1 && pop)) begin
            if (rr != nbm) begin
              rr <= rr + 5'd1;
              ms <= M_TILE;
            end else if (rem != 16'(cnt)) begin      // the next chunk
              vbase <= vbase + 16'(cnt);
              rem   <= rem - 16'(cnt);
              cnt   <= ((rem - 16'(cnt)) > 16'(C)) ? (VW+1)'(C) : (VW+1)'(rem - 16'(cnt));
              ms    <= M_AREQ;
            end else if (occ != '0) begin            // the job's last part row: one more burst, padded
              pad_go <= 1'b1;
              ms     <= M_RFL;
            end else begin                           // the job's last write is done
              ms        <= M_IDLE;
              job_ready <= 1'b1;
              job_done  <= 1'b1;
            end
          end
        end
        default: ms <= M_IDLE;
      endcase

      // the write burst's slots: wd_valid while the burst is under way, slots remain and the queue holds a word
      // (registered: the slots and the queue after this edge); never outside a write burst
      if ((ms == M_WREQ) & rq_valid & rq_ready)
        wd_valid <= (qn_n != 3'd0);
      else
        wd_valid <= ((sleft - {31'd0, pop}) != 32'd0) & (qn_n != 3'd0);

      // the weight loader: one burst per tile into the shadow registers, one tile ahead of the array, only while the
      // array computes (ld_ok). The memory buffers nothing: a burst is requested only when the last swap will have
      // passed every cell by the time its first beat can come, so that every beat is taken as it comes
      ld <= '0;
      case (ls)
        L_IDLE: begin
          if ((tiles != 11'd0) & ~sh_full & ~start_pass & ld_ok & ~rq_valid
              & (wave <= 16'((LAT > 2 ? LAT : 2) + 1))) begin
            rq_valid  <= 1'b1;
            rq.write  <= 1'b0;
            rq.region <= 2'd0;
            rq.row    <= 32'((((32'(lr) << lgq) + 32'(lc)) << LGE) >> LGR);
            rq.count  <= 32'(E >> LGR);
            ls        <= L_REQ;
          end
        end
        L_REQ: begin
          if (rq_valid & rq_ready) begin
            rq_valid <= 1'b0;
            ls       <= L_RX;
            li       <= '0;
            tiles    <= tiles - 11'd1;
            lc       <= (lc == nbm) ? 5'd0 : lc + 5'd1;
            if (lc == nbm) lr <= lr + 5'd1;
          end
        end
        L_RX: begin
          // a beat may land in the shadow registers only when the last swap has passed (wave = 0)
          rd_ready <= (wave <= 16'd1) & ~(rd_take & (li == (LGE+1)'(E - 1)));
          if (rd_take) begin
            ld[li[LGE-1:0]] <= 1'b1;
            li <= li + 1'b1;
            if (li == (LGE+1)'(E - 1)) begin
              sh_full <= 1'b1;
              ls      <= L_IDLE;
            end
          end
        end
        default: ls <= L_IDLE;
      endcase
    end
  end
endmodule

// The activation buffer of a chunk: 2^LGC E vectors of up to 32 segments, 2^(LGC+5) E words of 16 E bits, in banks of
// 1,024 words, each word in E/4 catalogue blocks of 64 bits. One access a cycle: a write (`wr`, from the memory) or a read (`rd`,
// for the passes), never both. A read's word is `q` two cycles after the inputs: the block's own register, then this
// module's, after the bank's pick.
module gemm2_abuf #(parameter int LGE = 2, parameter int LGC = 1) (
  input  logic                   clk,
  input  logic [((LGE + LGC + 5 > 10) ? LGE + LGC + 5 : 10)-1:0] addr,   // the bank, then the word in its bank
  input  logic [16*(1<<LGE)-1:0] wd,
  input  logic                   rd, wr,
  output logic [16*(1<<LGE)-1:0] q
);
  localparam int E = 1 << LGE;
  localparam int MEMW = 16 * E;
  localparam int AW = (LGE + LGC + 5 > 10) ? LGE + LGC + 5 : 10;
  localparam int NB = ((E << LGC) > 32) ? (E << LGC) / 32 : 1;   // banks of 1,024 words
  localparam int NS = E / 4;                                // 64-bit slices
  logic [MEMW*NB-1:0] dout;
  logic [MEMW*(NB+1)-1:0] pick;
  logic [NB-1:0] sel, sel_q;
  for (genvar b = 0; b < NB; b++) begin : g_bank
    if (NB == 1) begin : g_one
      assign sel[b] = 1'b1;
    end else begin : g_many
      assign sel[b] = (addr[AW-1:10] == b);
    end
    for (genvar k = 0; k < NS; k++) begin : g_slice
      srambank_256x4x64_6t122 m (.clk(clk), .ADDRESS(addr[9:0]), .wd(wd[64*k +: 64]), .banksel(sel[b] & (rd | wr)),
                                 .read(rd & ~wr), .write(wr), .dataout(dout[MEMW*b + 64*k +: 64]));
    end
  end
  assign pick[MEMW-1:0] = '0;
  for (genvar b = 0; b < NB; b++) begin : g_pick
    assign pick[MEMW*(b+1) +: MEMW] = pick[MEMW*b +: MEMW] | (sel_q[b] ? dout[MEMW*b +: MEMW] : '0);
  end
  always_ff @(posedge clk) begin
    sel_q <= sel & {NB{rd & ~wr}};
    q     <= pick[MEMW*NB +: MEMW];
  end
endmodule

// The results' staging ring: 2^RW words of 16 E bits (RW 9 or 10), E/4 catalogue blocks of 512 or 1,024 x 64; one
// access a cycle, a write (`wr`) or a read (`rd`), never both. A read's word is on `q` in the cycle after the inputs
// (the blocks' register).
module gemm2_rbuf #(parameter int LGE = 2, parameter int RW = 9) (
  input  logic                   clk,
  input  logic [RW-1:0]          addr,
  input  logic [16*(1<<LGE)-1:0] wd,
  input  logic                   rd, wr,
  output logic [16*(1<<LGE)-1:0] q
);
  localparam int E = 1 << LGE;
  for (genvar k = 0; k < E / 4; k++) begin : g_slice
    if (RW == 9) begin : g_512
      srambank_128x4x64_6t122 m (.clk(clk), .ADDRESS(addr), .wd(wd[64*k +: 64]), .banksel(rd | wr), .read(rd & ~wr),
                                 .write(wr), .dataout(q[64*k +: 64]));
    end else begin : g_1024
      srambank_256x4x64_6t122 m (.clk(clk), .ADDRESS(addr), .wd(wd[64*k +: 64]), .banksel(rd | wr), .read(rd & ~wr),
                                 .write(wr), .dataout(q[64*k +: 64]));
    end
  end
endmodule

// The input skew of the inner-product array: pair t of the activation segment (and the swap tag) is delayed t + 1
// cycles, so that every cell of a row sees its pair one cycle after its left neighbour's. The activation
// correction sum_t x[2t] * x[2t+1] (modulo 2^SW) is formed from every column's first register and leaves
// H + 2 cycles after the segment: the cycle row 0 writes the segment's sum.
module gemm_skewp #(parameter int LGE = 2) (
  input  logic                   clk,
  input  logic                   swap,
  input  logic [16*(1<<LGE)-1:0] x,
  output logic [(1<<(LGE-1))-1:0] swap_o,
  output logic [16*(1<<LGE)-1:0] x_o,
  output logic [32+LGE:0]        cx
);
  localparam int E = 1 << LGE;
  localparam int H = E / 2;
  localparam int SW = 33 + LGE;
  localparam int PAD = H - LGE / 2;                 // the delay line behind the tree, >= 1
  logic [SW*H-1:0] pe;
  for (genvar t = 0; t < H; t++) begin : g_col
    logic [33*(t+1)-1:0] d;
    logic [31:0]         p;
    if (t == 0) begin : g_first
      always_ff @(posedge clk) d <= {swap, x[31:0]};
    end else begin : g_rest
      always_ff @(posedge clk) d <= {d[33*t-1:0], swap, x[32*t +: 32]};
    end
    always_ff @(posedge clk) p <= {16'd0, d[15:0]} * {16'd0, d[31:16]};
    assign swap_o[t]        = d[33*t + 32];
    assign x_o[32*t +: 32]  = d[33*t +: 32];
    assign pe[SW*t +: SW]   = {{(SW-32){1'b0}}, p};
  end
  logic [SW-1:0]     cxs;
  logic [SW*PAD-1:0] dl;
  gemm_sum #(.LGE(LGE), .W(SW)) tree (.clk(clk), .d(pe), .q(cxs));
  if (PAD == 1) begin : g_one
    always_ff @(posedge clk) dl <= cxs;
  end else begin : g_line
    always_ff @(posedge clk) dl <= {dl[SW*(PAD-1)-1:0], cxs};
  end
  assign cx = dl[SW*(PAD-1) +: SW];
endmodule

// The weight correction of one tile row (one beat): -sum_t w[2t] * w[2t+1] modulo 2^SW, 1 + LGE/2 cycles.
module gemm_wcorr #(parameter int LGE = 2) (
  input  logic                   clk,
  input  logic [16*(1<<LGE)-1:0] w,
  output logic [32+LGE:0]        ncw
);
  localparam int H = 1 << (LGE - 1);
  localparam int SW = 33 + LGE;
  logic [SW*H-1:0] pe;
  for (genvar t = 0; t < H; t++) begin : g_p
    logic signed [31:0] p;
    always_ff @(posedge clk) p <= -($signed(w[32*t +: 16]) * $signed(w[32*t+16 +: 16]));
    assign pe[SW*t +: SW] = {{(SW-32){p[31]}}, p};
  end
  gemm_sum #(.LGE(LGE), .W(SW)) tree (.clk(clk), .d(pe), .q(ncw));
endmodule

// The sum of 2^(LGE-1) values modulo 2^W: a tree, four values per register stage, LGE/2 stages.
module gemm_sum #(parameter int LGE = 2, parameter int W = 35) (
  input  logic                        clk,
  input  logic [W*(1<<(LGE-1))-1:0]   d,
  output logic [W-1:0]                q
);
  localparam int H = 1 << (LGE - 1);
  localparam int TS = LGE / 2;
  if (TS == 0) begin : g_wire
    assign q = d[W-1:0];
  end else begin : g_tree
    logic [W*H*TS-1:0] vr;                                 // stage s's outputs in slot s (unused entries are 0)
    logic [W*H*TS-1:0] vi;                                 // stage s's inputs in slot s
    assign vi[W*H-1:0] = d;
    for (genvar s = 1; s < TS; s++) begin : g_in
      assign vi[W*H*s +: W*H] = vr[W*H*(s-1) +: W*H];
    end
    for (genvar s = 0; s < TS; s++) begin : g_st
      localparam int NI = H >> (2 * s);
      localparam int G = (NI >= 4) ? 4 : 2;
      for (genvar k = 0; k < H; k++) begin : g_k
        if (k < NI / G) begin : g_add
          if (G == 4) begin : g_four
            always_ff @(posedge clk)
              vr[W*H*s + W*k +: W] <= (vi[W*H*s + W*(4*k) +: W] + vi[W*H*s + W*(4*k+1) +: W])
                                    + (vi[W*H*s + W*(4*k+2) +: W] + vi[W*H*s + W*(4*k+3) +: W]);
          end else begin : g_two
            always_ff @(posedge clk)
              vr[W*H*s + W*k +: W] <= vi[W*H*s + W*(2*k) +: W] + vi[W*H*s + W*(2*k+1) +: W];
          end
        end else begin : g_zero
          always_ff @(posedge clk) vr[W*H*s + W*k +: W] <= '0;
        end
      end
    end
    assign q = vr[W*H*(TS-1) +: W];
  end
endmodule

// The inner-product array: E rows; activations, their correction, the swap tag and the accumulate control travel
// down the rows.
module gemm_arrayf #(parameter int LGE = 2) (
  input  logic                clk,
  input  logic [(1<<LGE)-1:0] ld,
  input  logic [16*(1<<LGE)-1:0] w_d,
  input  logic [(1<<LGE)-1:0] cld,
  input  logic [32+LGE:0]     cw_d,
  input  logic [(1<<(LGE-1))-1:0] swap,
  input  logic [16*(1<<LGE)-1:0] x,
  input  logic [32+LGE:0]     cx,
  input  logic                a_rd, a_first,
  input  logic [LGE+1:0]      a_v,
  input  logic                r_rd,
  input  logic [LGE+1:0]      r_v,
  input  logic [15:0]         mul,
  input  logic [5:0]          shift,
  input  logic [15:0]         zp, lo, hi,
  output logic [16*(1<<LGE)-1:0] y
);
  localparam int E = 1 << LGE;
  localparam int H = E / 2;
  localparam int MEMW = 16 * E;
  localparam int SW = 33 + LGE;
  logic [H*(E+1)-1:0]     sw;
  logic [MEMW*(E+1)-1:0]  xx;
  logic [SW*(E+1)-1:0]    cc;
  logic [E:0]             ard, afi;
  logic [(LGE+2)*(E+1)-1:0] av;
  assign sw[H-1:0]    = swap;
  assign xx[MEMW-1:0] = x;
  assign cc[SW-1:0]   = cx;
  assign ard[0]       = a_rd;
  assign afi[0]       = a_first;
  assign av[LGE+1:0]  = a_v;
  for (genvar i = 0; i < E; i++) begin : g_row
    gemm_rowf #(.LGE(LGE)) u (
      .clk(clk), .ld(ld[i]), .w_d(w_d), .cld(cld[i]), .cw_d(cw_d), .swap_in(sw[H*i +: H]),
      .x_in(xx[MEMW*i +: MEMW]), .cx_in(cc[SW*i +: SW]),
      .a_rd(ard[i]), .a_first(afi[i]), .a_v(av[(LGE+2)*i +: LGE+2]), .r_rd(r_rd), .r_v(r_v),
      .mul(mul), .shift(shift), .zp(zp), .lo(lo), .hi(hi),
      .swap_out(sw[H*(i+1) +: H]), .x_out(xx[MEMW*(i+1) +: MEMW]), .cx_out(cc[SW*(i+1) +: SW]),
      .a_rd_o(ard[i+1]), .a_first_o(afi[i+1]), .a_v_o(av[(LGE+2)*(i+1) +: LGE+2]),
      .y(y[16*i +: 16]));
  end
endmodule

// One row of the inner-product array: E/2 cells, the row's weight correction (shadow and active, the active one
// starts the sum chain), the row's accumulator memory (two blocks, even and odd vectors) and its output stage.
// The activation correction arrives in the cycle the chain's sum is written, and goes on to the next row.
module gemm_rowf #(parameter int LGE = 2) (
  input  logic                clk,
  input  logic                ld,
  input  logic [16*(1<<LGE)-1:0] w_d,
  input  logic                cld,
  input  logic [32+LGE:0]     cw_d,
  input  logic [(1<<(LGE-1))-1:0] swap_in,
  input  logic [16*(1<<LGE)-1:0] x_in,
  input  logic [32+LGE:0]     cx_in,
  input  logic                a_rd, a_first,
  input  logic [LGE+1:0]      a_v,
  input  logic                r_rd,
  input  logic [LGE+1:0]      r_v,
  input  logic [15:0]         mul,
  input  logic [5:0]          shift,
  input  logic [15:0]         zp, lo, hi,
  output logic [(1<<(LGE-1))-1:0] swap_out,
  output logic [16*(1<<LGE)-1:0] x_out,
  output logic [32+LGE:0]     cx_out,
  output logic                a_rd_o, a_first_o,
  output logic [LGE+1:0]      a_v_o,
  output logic [15:0]         y
);
  localparam int E = 1 << LGE;
  localparam int H = E / 2;
  localparam int SW = 33 + LGE;
  logic [SW-1:0]       cw_sh, cw_act;
  logic [SW*(H+1)-1:0] s;
  assign s[SW-1:0] = cw_act;
  for (genvar t = 0; t < H; t++) begin : g_cell
    gemm_cellf #(.SW(SW)) u (.clk(clk), .ld(ld), .w_d(w_d[32*t +: 32]), .swap_in(swap_in[t]),
                             .x_in(x_in[32*t +: 32]), .s_in(s[SW*t +: SW]), .swap_out(swap_out[t]),
                             .x_out(x_out[32*t +: 32]), .s_out(s[SW*(t+1) +: SW]));
  end

  logic        r_sel;
  logic [SW-1:0] ip;                                  // the slice's inner product modulo 2^SW
  logic [47:0] d0, d1, wd;
  logic        rd0, rd1, wr0, wr1;
  logic [7:0]  ad0, ad1;
  assign ip  = s[SW*H +: SW] - cx_in;
  assign wr0 = a_rd_o & ~a_v_o[0];
  assign wr1 = a_rd_o &  a_v_o[0];
  assign rd0 = (a_rd & ~a_v[0]) | (r_rd & ~r_v[0]);
  assign rd1 = (a_rd &  a_v[0]) | (r_rd &  r_v[0]);
  assign ad0 = wr0 ? 8'(a_v_o[LGE+1:1]) : a_rd ? 8'(a_v[LGE+1:1]) : 8'(r_v[LGE+1:1]);
  assign ad1 = wr1 ? 8'(a_v_o[LGE+1:1]) : a_rd ? 8'(a_v[LGE+1:1]) : 8'(r_v[LGE+1:1]);
  assign wd  = (a_first_o ? 48'd0 : (a_v_o[0] ? d1 : d0)) + {{(48-SW){ip[SW-1]}}, ip};
  srambank_64x4x48_6t122 m0 (.clk(clk), .ADDRESS(ad0), .wd(wd), .banksel(rd0 | wr0), .read(rd0 & ~wr0),
                             .write(wr0), .dataout(d0));
  srambank_64x4x48_6t122 m1 (.clk(clk), .ADDRESS(ad1), .wd(wd), .banksel(rd1 | wr1), .read(rd1 & ~wr1),
                             .write(wr1), .dataout(d1));
  always_ff @(posedge clk) begin
    if (cld) cw_sh <= cw_d;
    if (swap_out[0]) cw_act <= cw_sh;
    cx_out    <= cx_in;
    a_rd_o    <= a_rd;
    a_first_o <= a_first;
    a_v_o     <= a_v;
    if (r_rd) r_sel <= r_v[0];
  end
  gemm_scale sc (.clk(clk), .d0(d0), .d1(d1), .sel(r_sel), .mul(mul), .shift(shift), .zp(zp), .lo(lo), .hi(hi),
                 .y(y));
endmodule

// One cell of the inner-product array: (w0 + x1) * (w1 + x0) added to the row's sum chain; (w0, w1) is a pair of
// weights, double-buffered as in par (`ld` loads the shadow, the tag `swap_in` moves it into the active register),
// (x0, x1) the pair of activations. The pre-adders are registered; the product and the chain add share a cycle.
module gemm_cellf #(parameter int SW = 35) (
  input  logic          clk,
  input  logic          ld,
  input  logic [31:0]   w_d,
  input  logic          swap_in,
  input  logic [31:0]   x_in,
  input  logic [SW-1:0] s_in,
  output logic          swap_out,
  output logic [31:0]   x_out,
  output logic [SW-1:0] s_out
);
  logic [31:0]        w_sh, w_act;
  logic signed [17:0] a, b;
  logic [16:0]        au, bu;
  logic [33:0]        core;
  logic signed [47:0] p;
  assign au = $unsigned(a) + 18'd32768;
  assign bu = $unsigned(b) + 18'd32768;
  assign core = au * bu;
  assign p = $signed({14'b0, core})
           - ($signed({31'b0, au}) <<< 15)
           - ($signed({31'b0, bu}) <<< 15)
           + 48'sd1073741824;
  always_ff @(posedge clk) begin
    if (ld) w_sh <= w_d;
    if (swap_in) w_act <= w_sh;
    swap_out <= swap_in;
    x_out    <= x_in;
    a        <= $signed({{2{w_act[15]}}, w_act[15:0]})  + $signed({2'b00, x_in[31:16]});
    b        <= $signed({{2{w_act[31]}}, w_act[31:16]}) + $signed({2'b00, x_in[15:0]});
    s_out    <= s_in + p[SW-1:0];
  end
endmodule

// The output stage on one sum, five register stages, none longer than the cell's multiply-accumulate:
//   1  the sum times M, in two halves (the exact sum fits 44 bits: at most 4096 products below 2^31)
//   2  the product
//   3  the product, doubled, shifted right by s: its low 20 bits, and whether it fits them
//   4  rounded (half up) and the zero point added
//   5  clamped
// floor((p + 2^(s-1)) / 2^s) = ((2p >> s) + 1) >> 1 for every s >= 0 (for s = 0: (2p + 1) >> 1 = p).
module gemm_scale (
  input  logic        clk,
  input  logic [47:0] d0, d1,
  input  logic        sel,
  input  logic [15:0] mul,
  input  logic [5:0]  shift,
  input  logic [15:0] zp, lo, hi,
  output logic [15:0] y
);
  logic signed [43:0] a;
  logic signed [38:0] ph;
  logic        [37:0] pl;
  logic signed [59:0] p;
  logic signed [60:0] q;
  logic signed [19:0] q20;
  logic signed [20:0] r, t;
  logic               fit, neg, fit_t, neg_t;
  assign a = sel ? d1[43:0] : d0[43:0];
  assign q = $signed({p, 1'b0}) >>> shift;
  assign r = ($signed({q20[19], q20}) + 21'sd1) >>> 1;
  always_ff @(posedge clk) begin
    ph    <= $signed(a[43:22]) * $signed({1'b0, mul});
    pl    <= a[21:0] * mul;
    p     <= $signed({ph, 22'd0}) + $signed({1'b0, pl});
    q20   <= q[19:0];
    fit   <= (q[60:19] == {42{q[19]}});
    neg   <= q[60];
    t     <= r + $signed({5'd0, zp});
    fit_t <= fit;
    neg_t <= neg;
    if (~fit_t)                         y <= neg_t ? lo : hi;
    else if (t < $signed({5'd0, lo})) y <= lo;
    else if (t > $signed({5'd0, hi})) y <= hi;
    else                                y <= t[15:0];
  end
endmodule
