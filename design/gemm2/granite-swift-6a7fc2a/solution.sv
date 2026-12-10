                                                                                  
                                                                                                                      
                                                                                                                      
  
                                                                                                           
                                                                                                                  
                                                                                                                    
                                                                        
  
                                                                                                                      
                                                                                                                  
                                                                                                                  
                                                                                                                  
                                                                                                                     
                                                                                                                    
                                                                                                                   
                                                                                                                      
                                                                                                         
  
                                                                                                                     
                                                                                                                    
                                                                                                                    
// Borrowed base: threshold3 RW8 capacity-corrected record 585a56d84de9.
// The other gemm2 entry change: share the skewed product columns' swap delay
// in one global vector; payload timing and arithmetic remain unchanged.
// Built on the queue3 overlap entry; this entry adds the measured G8/G4/G2 sum grouping.
// This entry also narrows the correction ports to the 32+LGE-bit values consumed by the array.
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
  localparam int VW = LGE + 2;                                                                                   
  localparam int LGC = 1;                                                         
  localparam int C = E << LGC;
  localparam int AW = (LGE + LGC + 5 > 10) ? LGE + LGC + 5 : 10;                                     
  localparam int RW = (LGE == 7 && LGR == 5) ? 8 : ((C + R > 512) ? 10 : 9);
  localparam int DRAIN_START = (RW == 8 && LAT >= 35 && C > LAT + 2) ? C - LAT - 3 : (RW == 8 ? C : 2*C);                                                                   
  localparam int DL = E / 2 + 4;                                                                       
  localparam int DRAIN = 3 * (E / 2) + 6;                                                                 
  localparam int QW = (LGE == 7 && LGR == 5) ? 9 : 10;
  localparam int SW = 32 + LGE;                                                               
  localparam int TS = LGE / 2;                                                                          

                 
  logic [2:0]  lgq;                                                 
  logic [4:0]  nbm;                                              
  logic [15:0] rem, vbase;
  logic [15:0] mul, zp, lo, hi;
  logic [5:0]  shift;
  logic [VW-1:0] cnt;                                                                
  logic [AW-1:0] abase;                                                                                    

                           
  typedef enum logic [3:0] {M_IDLE, M_AREQ, M_ARX, M_TILE, M_RUN, M_DRAIN, M_RO, M_RFL, M_WREQ, M_WTX, M_WAIT, M_DONE}
    mstate_t;
  mstate_t     ms;
  typedef enum logic [1:0] {W_IDLE, W_REQ, W_TX} wstate_t;
  wstate_t     ws;
  logic        overlap;
  logic [4:0]  rr, cc;                                                                   
  logic [VW-2:0] rv;                                                         
  logic [7:0]  dcnt;                                                 
  logic [16:0] arow;                                                                                 
  logic [16:0] wrow;                                                                  
  logic [AW-1:0] aidx;                                                                                          
  logic [AW:0] aend;                                                                                                      
  logic        pad_go;                                                                                       
  logic [8:0]  wcount;                                                                  

                                           
  logic            swap0, swap;                                                                                       
  logic [E-1:0]    ld;
  logic [MEMW-1:0] wbeat;
  logic [DL*(VW+1)-1:0] actl;                                                                     
  logic            r_rd;
  logic [VW-2:0]   r_v;
  logic [5:0]      t_valid;                                                     
  logic [AW-1:0]   ab_addr;
  logic            ab_rd, ab_wr;
  logic [MEMW-1:0] ab_wd;

                                         
  logic [RW-1:0]   sp_w, sp_r;                                                     
  logic [RW:0]     occ;                                                                                 
  logic [RW-1:0]   rb_addr;
  logic            rb_rd, rb_wr;
  logic [QW-1:0]   wleft;                                                                                  
  logic [QW-1:0]   sleft;                                                                      
  logic [1:0]      qn;                                                                                  
  logic [MEMW-1:0] q1, q2;
  logic [1:0]      inflt;                                                                                   
  logic            cap;                                                                                            

                           
  typedef enum logic [1:0] {L_IDLE, L_REQ, L_RX} lstate_t;
  lstate_t     ls;
  logic [10:0] tiles;                                                                        
  logic [4:0]  lr, lc;
  logic [LGE-1:0] li;
  logic        sh_full;
  logic [6:0]  wave;                                                                                    
  logic        ld_ok;                                                                                  

  logic [E/2-1:0]  sk_swap;
  logic [SW-1:0]   sk_cx, cw_d;
  logic [E*(TS+1)-1:0] ldd;                                                                                  
  logic [MEMW-1:0] sk_x, ya, x_data, rb_q;

  gemm2_abuf #(.LGE(LGE), .LGC(LGC)) abuf (.clk(clk), .addr(ab_addr), .wd(ab_wd), .rd(ab_rd), .wr(ab_wr), .q(x_data));
  gemm2_rbuf #(.LGE(LGE), .RW(RW)) rbuf (.clk(clk), .addr(rb_addr), .wd(ya), .rd(rb_rd), .wr(rb_wr), .q(rb_q));
  gemm_skewp #(.LGE(LGE)) skew (.clk(clk), .swap(swap), .x(x_data), .swap_o(sk_swap), .x_o(sk_x), .cx(sk_cx));
  gemm_wcorr #(.LGE(LGE)) wcorr (.clk(clk), .w(wbeat), .ncw(cw_d));
  gemm_arrayf #(.LGE(LGE)) array (
    .clk(clk), .ld(ld), .w_d(wbeat), .cld(ldd[E*TS +: E]), .cw_d(cw_d), .swap(sk_swap), .x(sk_x), .cx(sk_cx),
    .a_rd(actl[DL*(VW+1)-1]), .a_first(actl[DL*(VW+1)-2]), .a_v(actl[DL*(VW+1)-3 -: (VW-1)]),
    .r_rd(r_rd), .r_v(r_v), .mul(mul), .shift(shift), .zp(zp), .lo(lo), .hi(hi), .y(ya));

  logic        start_pass, rd_take, wd_take, port_idle, push, pop, issue;
  logic [1:0]  qn_n;
  assign rd_take    = rd_valid & rd_ready;
  assign wd_take    = wd_valid & wd_ready;
  assign start_pass = (ms == M_TILE) & sh_full & ~ab_rd;                                                      
  assign ld_ok      = ((ms == M_TILE) | (ms == M_RUN) | (ms == M_DRAIN) | (ms == M_RO) | (ms == M_RFL))
                    & (~overlap | (ws == W_IDLE));
  assign port_idle  = (ls == L_IDLE) & ~rq_valid;
                                                                                                        
  assign pop   = wd_take;
  assign push  = cap;
  assign qn_n  = qn + {2'd0, push} - {2'd0, pop};
                                                                                                              
  assign issue = (wleft != 32'd0) & ({1'b0, qn_n} + {2'd0, inflt} - {3'd0, cap} <= 4'd2) & ~t_valid[4];

  always_ff @(posedge clk) begin
                                                                    
    actl    <= {actl[(DL-1)*(VW+1)-1:0], ((ms == M_RUN) | start_pass), (cc == 5'd0), (start_pass ? (VW-1)'(0) : rv)};
    t_valid <= {t_valid[4:0], r_rd};
    swap    <= swap0;
    if (rd_take) wbeat <= rd_data;
    ldd <= rst ? '0 : (E*(TS+1))'({ldd, ld});
    ab_wd   <= rd_data;

    if (rst) begin
      ms        <= M_IDLE;
      ws        <= W_IDLE;
      overlap   <= 1'b0;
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
      wave      <= 7'd0;
      rq        <= '0;
      rb_rd     <= 1'b0;
      rb_wr     <= 1'b0;
      cap       <= 1'b0;
      qn        <= 2'd0;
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
      if (overlap) begin
        case (ws)
          W_REQ: begin
            if (rq_valid & rq_ready) begin
              rq_valid <= 1'b0;
              wrow     <= wrow + wcount;
              sleft    <= wcount << LGR;
              ws       <= W_TX;
            end
          end
          W_TX: begin
            if (sleft == 32'd0 || (sleft == 32'd1 && pop)) begin
              ws      <= W_IDLE;
              overlap <= 1'b0;
            end
          end
          default: ws <= W_IDLE;
        endcase
      end
      if (wave != 7'd0) wave <= wave - 7'd1;

                                                                                                             
                                                                                                                       
                                                                                                              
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
        q2      <= push && qn == 3'd3 ? rb_q : q2;
      end else if (push) begin
        if (qn == 3'd0) wd_data <= rb_q;
        if (qn == 3'd1) q1 <= rb_q;
        if (qn == 3'd2) q2 <= rb_q;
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
        M_AREQ: begin                                                                                   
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
        M_ARX: begin                                                                                             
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
          if (start_pass) begin                                                                            
            swap0   <= 1'b1;
            sh_full <= 1'b0;
            wave    <= 7'(E / 2);
            ab_rd   <= 1'b1;
            ab_addr <= abase;
            rv      <= (VW+1)'(1);
            ms      <= (cnt == (VW+1)'(1)) ? ((cc == nbm) ? M_DRAIN : M_TILE) : M_RUN;
            if (cnt == (VW+1)'(1)) begin
              cc    <= (cc == nbm) ? 5'd0 : cc + 5'd1;
              abase <= (cc == nbm) ? '0 : abase + AW'(cnt);
            end
            dcnt    <= 8'(DRAIN);
          end
        end
        M_RUN: begin
          ab_rd   <= 1'b1;
          ab_addr <= abase + AW'(rv);
          if (rv != (cnt - 1'b1)) rv <= rv + 1'b1;
          dcnt    <= 8'(DRAIN);
          if (rv == (cnt - 1'b1)) begin
            cc    <= (cc == nbm) ? 5'd0 : cc + 5'd1;
            abase <= (cc == nbm) ? '0 : abase + AW'(cnt);
            ms    <= (cc == nbm) ? M_DRAIN : M_TILE;
          end
        end
        M_DRAIN: begin                                                                                            
          dcnt <= dcnt - 8'd1;
          rv   <= '0;
          if (dcnt == 8'd0) ms <= M_RO;
        end
        M_RO: begin                                                                                            
          r_rd <= 1'b1;
          r_v  <= rv;
          if (rv == (cnt - 1'b1)) ms <= M_RFL;
          else rv <= rv + 1'b1;
        end
        M_RFL: begin                                                                                        
          if (~r_rd & (t_valid == 6'd0) & port_idle & (sh_full | tiles == 11'd0)) begin
            if (((cnt == (VW+1)'(C)) && ((occ >= (RW+1)'(DRAIN_START)) || (rr == nbm))) ||
                ((cnt != (VW+1)'(C)) && ((occ >> LGR) != '0 || pad_go))) begin
                                                                                                                     
                                                                                                                   
                          
              wcount <= pad_go ? 32'd1 : 32'(occ >> LGR);
              wleft  <= pad_go ? 32'(R) : 32'(occ >> LGR) << LGR;
              occ    <= pad_go ? '0 : occ - ((occ >> LGR) << LGR);
              if (cnt == (VW+1)'(C) && LAT >= 35) begin
                rq_valid  <= 1'b1;
                rq.write  <= 1'b1;
                rq.region <= 2'd2;
                rq.row    <= wrow;
                rq.count  <= pad_go ? 32'd1 : 32'(occ >> LGR);
                overlap   <= 1'b1;
                ws        <= W_REQ;
                if (rr != nbm) begin
                  rr <= rr + 5'd1;
                  ms <= M_TILE;
                end else begin
                  ms <= M_WAIT;
                end
              end else begin
                ms     <= M_WREQ;
              end
            end else
              ms <= M_WTX;                                                                    
          end
        end
        M_WREQ: begin                                                                                                                        
          if (~rq_valid) begin
            if ((cnt == (VW+1)'(C) && LAT >= 35) || (qn != 3'd0)) begin
              rq_valid  <= 1'b1;
              rq.write  <= 1'b1;
              rq.region <= 2'd2;
              rq.row    <= wrow;
              rq.count  <= wcount;
            end
          end else if (rq_ready) begin                                                                  
            rq_valid <= 1'b0;
            wrow     <= wrow + wcount;
            sleft    <= wcount << LGR;
            ms       <= M_WTX;
          end
        end
        M_WTX: begin                                                                                                
          if (sleft == 32'd0 || (sleft == 32'd1 && pop)) begin
            if (rr != nbm) begin
              rr <= rr + 5'd1;
              ms <= M_TILE;
            end else if (rem != 16'(cnt)) begin                       
              vbase <= vbase + 16'(cnt);
              rem   <= rem - 16'(cnt);
              cnt   <= ((rem - 16'(cnt)) > 16'(C)) ? (VW+1)'(C) : (VW+1)'(rem - 16'(cnt));
              ms    <= M_AREQ;
            end else if (occ != '0) begin                                                              
              pad_go <= 1'b1;
              ms     <= M_RFL;
            end else begin                                                          
              ms        <= M_IDLE;
              job_ready <= 1'b1;
              job_done  <= 1'b1;
            end
          end
        end
        M_WAIT: begin
          if (~overlap) begin
            if (rem != 16'(cnt)) begin
              vbase <= vbase + 16'(cnt);
              rem   <= rem - 16'(cnt);
              cnt   <= ((rem - 16'(cnt)) > 16'(C)) ? (VW+1)'(C) : (VW+1)'(rem - 16'(cnt));
              ms    <= M_AREQ;
            end else if (occ != '0) begin
              pad_go <= 1'b1;
              ms     <= M_RFL;
            end else begin
              ms        <= M_IDLE;
              job_ready <= 1'b1;
              job_done  <= 1'b1;
            end
          end
        end
        default: ms <= M_IDLE;
      endcase

                                                                                                                
                                                                                           
      if (overlap) begin
        if ((ws == W_REQ) & rq_valid & rq_ready)
          wd_valid <= (qn_n != 3'd0);
        else
          wd_valid <= ((sleft - {31'd0, pop}) != 32'd0) & (qn_n != 3'd0);
      end else if ((ms == M_WREQ) & rq_valid & rq_ready)
        wd_valid <= (qn_n != 3'd0);
      else
        wd_valid <= ((sleft - {31'd0, pop}) != 32'd0) & (qn_n != 3'd0);

                                                                                                                     
                                                                                                                   
                                                                                                       
      ld <= '0;
      case (ls)
        L_IDLE: begin
          if ((tiles != 11'd0) & ~sh_full & ~start_pass & ld_ok & ~rq_valid
              & (wave <= 8'((LAT > 2 ? LAT : 2) + 1))) begin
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
                                                                                                  
            rd_ready <= (wave <= 7'd1) & ~(rd_take & (li == (LGE+1)'(E - 1)));
          if (rd_take) begin
            ld[li[LGE-1:0]] <= 1'b1;
            if (li == (LGE+1)'(E - 1)) begin
              sh_full <= 1'b1;
              ls      <= L_IDLE;
            end else begin
              li <= li + 1'b1;
            end
          end
        end
        default: ls <= L_IDLE;
      endcase
    end
  end
endmodule

module gemm_cell_last_first #(parameter int SW = 35) (
  input  logic          clk,
  input  logic          ld,
  input  logic [31:0]   w_d,
  input  logic          swap_in,
  input  logic [31:0]   x_in,
  input  logic [SW-1:0] s_in,
  output logic          swap_out,
  output logic [SW-1:0] s_out
);
  logic [31:0] w_sh, w_act;
  logic [16:0] au, bu;
  logic [33:0] core;
  logic signed [47:0] p;
  assign core = au * bu;
  assign p = $signed({14'b0, core})
           - ($signed({31'b0, au}) <<< 15)
           - ($signed({31'b0, bu}) <<< 15)
           + 48'sd1073741824;
  always_ff @(posedge clk) begin
    if (ld) w_sh <= w_d;
    if (swap_in) begin
      w_act <= w_sh;
    end
        swap_out <= swap_in;
    au <= {1'b0, ~w_act[15], w_act[14:0]} + {1'b0, x_in[31:16]};
    bu <= {1'b0, ~w_act[31], w_act[30:16]} + {1'b0, x_in[15:0]};
    s_out <= s_in + p[SW-1:0];
  end
endmodule

module gemm_cell_last #(parameter int SW = 35) (
  input  logic          clk,
  input  logic          ld,
  input  logic [31:0]   w_d,
  input  logic          swap_in,
  input  logic [31:0]   x_in,
  input  logic [SW-1:0] s_in,
  output logic [SW-1:0] s_out
);
  logic [31:0] w_sh, w_act;
  logic [16:0] au, bu;
  logic [33:0] core;
  logic signed [47:0] p;
  assign core = au * bu;
  assign p = $signed({14'b0, core})
           - ($signed({31'b0, au}) <<< 15)
           - ($signed({31'b0, bu}) <<< 15)
           + 48'sd1073741824;
  always_ff @(posedge clk) begin
    if (ld) w_sh <= w_d;
    if (swap_in) w_act <= w_sh;
    au <= {1'b0, ~w_act[15], w_act[14:0]} + {1'b0, x_in[31:16]};
    bu <= {1'b0, ~w_act[31], w_act[30:16]} + {1'b0, x_in[15:0]};
    s_out <= s_in + p[SW-1:0];
  end
endmodule

                                                                                                                      
                                                                                                                                  
                                                                                                                     
                                   
module gemm2_abuf #(parameter int LGE = 2, parameter int LGC = 1) (
  input  logic                   clk,
  input  logic [((LGE + LGC + 5 > 10) ? LGE + LGC + 5 : 10)-1:0] addr,                                         
  input  logic [16*(1<<LGE)-1:0] wd,
  input  logic                   rd, wr,
  output logic [16*(1<<LGE)-1:0] q
);
  localparam int E = 1 << LGE;
  localparam int MEMW = 16 * E;
  localparam int AW = (LGE + LGC + 5 > 10) ? LGE + LGC + 5 : 10;
  localparam int NB = ((E << LGC) > 32) ? (E << LGC) / 32 : 1;                          
  localparam int NS = E / 4;                                                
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

                                                                                                                  
                                                                                                                     
                          
module gemm2_rbuf #(parameter int LGE = 2, parameter int RW = 9) (
  input  logic                   clk,
  input  logic [RW-1:0]          addr,
  input  logic [16*(1<<LGE)-1:0] wd,
  input  logic                   rd, wr,
  output logic [16*(1<<LGE)-1:0] q
);
  localparam int E = 1 << LGE;
  for (genvar k = 0; k < E / 4; k++) begin : g_slice
    if (RW == 8) begin : g_256
      srambank_64x4x64_6t122 m (.clk(clk), .ADDRESS(addr), .wd(wd[64*k +: 64]), .banksel(rd | wr), .read(rd & ~wr),
                                 .write(wr), .dataout(q[64*k +: 64]));
    end else if (RW == 9) begin : g_512
      srambank_128x4x64_6t122 m (.clk(clk), .ADDRESS(addr), .wd(wd[64*k +: 64]), .banksel(rd | wr), .read(rd & ~wr),
                                 .write(wr), .dataout(q[64*k +: 64]));
    end else begin : g_1024
      srambank_256x4x64_6t122 m (.clk(clk), .ADDRESS(addr), .wd(wd[64*k +: 64]), .banksel(rd | wr), .read(rd & ~wr),
                                 .write(wr), .dataout(q[64*k +: 64]));
    end
  end
endmodule

                                                                                                                  
                                                                                                         
                                                                                                         
                                                                            
module gemm_skewp #(parameter int LGE = 2) (
  input  logic                   clk,
  input  logic                   swap,
  input  logic [16*(1<<LGE)-1:0] x,
  output logic [(1<<(LGE-1))-1:0] swap_o,
  output logic [16*(1<<LGE)-1:0] x_o,
  output logic [32+LGE-1:0]      cx
);
  localparam int E = 1 << LGE;
  localparam int H = E / 2;
  localparam int MEMW = 16 * E;
  localparam int SW = 32 + LGE;
  localparam int CW = 31 + LGE;
  localparam int PAD = H - LGE / 2;                                                        
  logic [CW*H-1:0] pe;
  logic [H-1:0] sd;
  always_ff @(posedge clk) sd <= {sd[H-2:0], swap};
  for (genvar t = 0; t < H; t++) begin : g_col
    logic [32*(t+1)-1:0] d;
    logic [31:0]         p;
    if (t == 0) begin : g_first
      always_ff @(posedge clk) d <= x[31:0];
    end else begin : g_rest
      always_ff @(posedge clk) d <= {d[32*t-1:0], x[32*t +: 32]};
    end
    always_ff @(posedge clk) p <= {16'd0, d[15:0]} * {16'd0, d[31:16]};
    assign swap_o[t]        = sd[t];
    assign x_o[32*t +: 32]  = d[32*t +: 32];
    assign pe[CW*t +: CW]   = {{(CW-32){1'b0}}, p};
  end
  logic [CW-1:0]     cxs;
  logic [CW*PAD-1:0] dl;
  gemm_sum #(.LGE(LGE), .W(CW), .SIGNED(1'b0)) tree (.clk(clk), .d(pe), .q(cxs));
  if (PAD == 1) begin : g_one
    always_ff @(posedge clk) dl <= cxs;
  end else begin : g_line
    always_ff @(posedge clk) dl <= {dl[CW*(PAD-1)-1:0], cxs};
  end
  assign cx = {{(SW-CW){1'b0}}, dl[CW*(PAD-1) +: CW]};
endmodule

                                                                                                          
module gemm_wcorr #(parameter int LGE = 2) (
  input  logic                   clk,
  input  logic [16*(1<<LGE)-1:0] w,
  output logic [32+LGE-1:0]      ncw
);
  localparam int H = 1 << (LGE - 1);
  localparam int SW = 32 + LGE;
  localparam int WW = 30 + LGE;
  logic [WW*H-1:0] pe;
  for (genvar t = 0; t < H; t++) begin : g_p
    logic signed [30:0] p;
    always_ff @(posedge clk) p <= -($signed(w[32*t +: 16]) * $signed(w[32*t+16 +: 16]));
    assign pe[WW*t +: WW] = {{(WW-31){p[30]}}, p};
  end
  logic [WW-1:0] ncs;
  gemm_sum #(.LGE(LGE), .W(WW), .SIGNED(1'b1)) tree (.clk(clk), .d(pe), .q(ncs));
  assign ncw = {{(SW-WW){ncs[WW-1]}}, ncs};
endmodule

                                                                                                
module gemm_sum #(parameter int LGE = 2, parameter int W = 35, parameter bit SIGNED = 1'b0) (
  input  logic                        clk,
  input  logic [W*(1<<(LGE-1))-1:0]   d,
  output logic [W-1:0]                q
);
  localparam int H = 1 << (LGE - 1);
  localparam int TS = LGE / 2;
  if (TS == 0) begin : g_wire
    assign q = d[W-1:0];
  end else begin : g_tree
    localparam int G0 = (H >= 16) ? 16 : ((H >= 8) ? 8 : ((H >= 4) ? 4 : 2));
    localparam int N0 = H / G0;
    localparam int W0 = SIGNED ? ((W < 31 + $clog2(G0)) ? W : 31 + $clog2(G0))
                               : ((W < 32 + $clog2(G0)) ? W : 32 + $clog2(G0));
    logic [W0*N0-1:0] v0;
    for (genvar k = 0; k < N0; k++) begin : g_first
      if (G0 == 16) begin : g_sixteen
        logic [W-1:0] s0, s1, s2, s3, s4, s5, s6, s7;
        assign s0 = d[W*(16*k) +: W] + d[W*(16*k+1) +: W];
        assign s1 = d[W*(16*k+2) +: W] + d[W*(16*k+3) +: W];
        assign s2 = d[W*(16*k+4) +: W] + d[W*(16*k+5) +: W];
        assign s3 = d[W*(16*k+6) +: W] + d[W*(16*k+7) +: W];
        assign s4 = d[W*(16*k+8) +: W] + d[W*(16*k+9) +: W];
        assign s5 = d[W*(16*k+10) +: W] + d[W*(16*k+11) +: W];
        assign s6 = d[W*(16*k+12) +: W] + d[W*(16*k+13) +: W];
        assign s7 = d[W*(16*k+14) +: W] + d[W*(16*k+15) +: W];
        always_ff @(posedge clk)
          v0[W0*k +: W0] <= ((s0 + s1) + (s2 + s3)) + ((s4 + s5) + (s6 + s7));
      end else if (G0 == 8) begin : g_eight
        always_ff @(posedge clk)
          v0[W0*k +: W0] <= (((d[W*(8*k) +: W] + d[W*(8*k+1) +: W])
                              + (d[W*(8*k+2) +: W] + d[W*(8*k+3) +: W]))
                              + ((d[W*(8*k+4) +: W] + d[W*(8*k+5) +: W])
                              + (d[W*(8*k+6) +: W] + d[W*(8*k+7) +: W])));
      end else if (G0 == 4) begin : g_four
        always_ff @(posedge clk)
          v0[W0*k +: W0] <= (d[W*(4*k) +: W] + d[W*(4*k+1) +: W])
                          + (d[W*(4*k+2) +: W] + d[W*(4*k+3) +: W]);
      end else begin : g_two
        always_ff @(posedge clk)
          v0[W0*k +: W0] <= d[W*(2*k) +: W] + d[W*(2*k+1) +: W];
      end
    end
    if (TS == 1) begin : g_last
      if (SIGNED) assign q = {{(W-W0){v0[W0-1]}}, v0[W0-1:0]};
      else assign q = {{(W-W0){1'b0}}, v0[W0-1:0]};
    end else begin : g_rest
      logic [W*H*(TS-1)-1:0] vr;
      logic [W*H*(TS-1)-1:0] vi;
      for (genvar k = 0; k < H; k++) begin : g_pad
        if (k < N0) begin : g_valid
          if (SIGNED) assign vi[W*k +: W] = {{(W-W0){v0[W0*k+W0-1]}}, v0[W0*k +: W0]};
          else assign vi[W*k +: W] = {{(W-W0){1'b0}}, v0[W0*k +: W0]};
        end else begin : g_zero
          assign vi[W*k +: W] = '0;
        end
      end
      for (genvar s = 2; s < TS; s++) begin : g_in
        assign vi[W*H*(s-1) +: W*H] = vr[W*H*(s-2) +: W*H];
      end
      for (genvar s = 1; s < TS; s++) begin : g_st
        localparam int NI = H >> (2 * s);
        localparam int G = (NI >= 8) ? 8 : ((NI >= 4) ? 4 : 2);
        for (genvar k = 0; k < H; k++) begin : g_k
          if (k < NI / G) begin : g_add
            if (G == 8) begin : g_eight
              always_ff @(posedge clk)
                vr[W*H*(s-1) + W*k +: W] <= (((vi[W*H*(s-1) + W*(8*k) +: W] + vi[W*H*(s-1) + W*(8*k+1) +: W])
                                                + (vi[W*H*(s-1) + W*(8*k+2) +: W] + vi[W*H*(s-1) + W*(8*k+3) +: W]))
                                                + ((vi[W*H*(s-1) + W*(8*k+4) +: W] + vi[W*H*(s-1) + W*(8*k+5) +: W])
                                                + (vi[W*H*(s-1) + W*(8*k+6) +: W] + vi[W*H*(s-1) + W*(8*k+7) +: W])));
            end else if (G == 4) begin : g_four
              always_ff @(posedge clk)
                vr[W*H*(s-1) + W*k +: W] <= (vi[W*H*(s-1) + W*(4*k) +: W] + vi[W*H*(s-1) + W*(4*k+1) +: W])
                                            + (vi[W*H*(s-1) + W*(4*k+2) +: W] + vi[W*H*(s-1) + W*(4*k+3) +: W]);
            end else begin : g_two
              always_ff @(posedge clk)
                vr[W*H*(s-1) + W*k +: W] <= vi[W*H*(s-1) + W*(2*k) +: W] + vi[W*H*(s-1) + W*(2*k+1) +: W];
            end
          end else begin : g_zero
            always_ff @(posedge clk) vr[W*H*(s-1) + W*k +: W] <= '0;
          end
        end
      end
      assign q = vr[W*H*(TS-2) +: W];
    end
  end
endmodule

// The inner-product array: E rows; activations, their correction, the swap tag and the accumulate control travel
// down the rows.
module gemm_arrayf #(parameter int LGE = 2) (
  input  logic                clk,
  input  logic [(1<<LGE)-1:0] ld,
  input  logic [16*(1<<LGE)-1:0] w_d,
  input  logic [(1<<LGE)-1:0] cld,
  input  logic [32+LGE-1:0]   cw_d,
  input  logic [(1<<(LGE-1))-1:0] swap,
  input  logic [16*(1<<LGE)-1:0] x,
  input  logic [32+LGE-1:0]   cx,
  input  logic                a_rd, a_first,
  input  logic [LGE:0]        a_v,
  input  logic                r_rd,
  input  logic [LGE:0]        r_v,
  input  logic [15:0]         mul,
  input  logic [5:0]          shift,
  input  logic [15:0]         zp, lo, hi,
  output logic [16*(1<<LGE)-1:0] y
);
  localparam int E = 1 << LGE;
  localparam int H = E / 2;
  localparam int MEMW = 16 * E;
  localparam int SW = 32 + LGE;
  logic [H*(E+1)-1:0]     sw;
  logic [MEMW*(E+1)-1:0]  xx;
  logic [SW*(E+1)-1:0]    cc;
  logic [E:0]             ard, afi;
  logic [(LGE+1)*(E+1)-1:0] av;
  assign sw[H-1:0]    = swap;
  assign xx[MEMW-1:0] = x;
  assign cc[SW-1:0]   = cx;
  assign ard[0]       = a_rd;
  assign afi[0]       = a_first;
  assign av[LGE:0]    = a_v;
  for (genvar i = 0; i < E; i++) begin : g_row
    if (i == E-1) begin : g_last
      gemm_rowf_last_noboundary #(.LGE(LGE)) u (
        .clk(clk), .ld(ld[i]), .w_d(w_d), .cld(cld[i]), .cw_d(cw_d), .swap_in(sw[H*i +: H]),
        .x_in(xx[MEMW*i +: MEMW]), .cx_in(cc[SW*i +: SW]),
        .a_rd(ard[i]), .a_first(afi[i]), .a_v(av[(LGE+1)*i +: LGE+1]), .r_rd(r_rd), .r_v(r_v),
        .mul(mul), .shift(shift), .zp(zp), .lo(lo), .hi(hi),
        .a_rd_o(ard[i+1]), .a_first_o(afi[i+1]), .a_v_o(av[(LGE+1)*(i+1) +: LGE+1]),
        .y(y[16*i +: 16]));
    end else begin : g_live
      gemm_rowf #(.LGE(LGE), .LAST(1'b0)) u (
        .clk(clk), .ld(ld[i]), .w_d(w_d), .cld(cld[i]), .cw_d(cw_d), .swap_in(sw[H*i +: H]),
        .x_in(xx[MEMW*i +: MEMW]), .cx_in(cc[SW*i +: SW]),
        .a_rd(ard[i]), .a_first(afi[i]), .a_v(av[(LGE+1)*i +: LGE+1]), .r_rd(r_rd), .r_v(r_v),
        .mul(mul), .shift(shift), .zp(zp), .lo(lo), .hi(hi),
        .swap_out(sw[H*(i+1) +: H]), .x_out(xx[MEMW*(i+1) +: MEMW]), .cx_out(cc[SW*(i+1) +: SW]),
        .a_rd_o(ard[i+1]), .a_first_o(afi[i+1]), .a_v_o(av[(LGE+1)*(i+1) +: LGE+1]),
        .y(y[16*i +: 16]));
    end
  end
endmodule

                                                                                                                
                                                                                                               
                                                                                                          
module gemm_rowf #(parameter int LGE = 2, parameter bit LAST = 1'b0) (
  input  logic                clk,
  input  logic                ld,
  input  logic [16*(1<<LGE)-1:0] w_d,
  input  logic                cld,
  input  logic [32+LGE-1:0]   cw_d,
  input  logic [(1<<(LGE-1))-1:0] swap_in,
  input  logic [16*(1<<LGE)-1:0] x_in,
  input  logic [32+LGE-1:0]   cx_in,
  input  logic                a_rd, a_first,
  input  logic [LGE:0]        a_v,
  input  logic                r_rd,
  input  logic [LGE:0]        r_v,
  input  logic [15:0]         mul,
  input  logic [5:0]          shift,
  input  logic [15:0]         zp, lo, hi,
  output logic [(1<<(LGE-1))-1:0] swap_out,
  output logic [16*(1<<LGE)-1:0] x_out,
  output logic [32+LGE-1:0]   cx_out,
  output logic                a_rd_o, a_first_o,
  output logic [LGE:0]        a_v_o,
  output logic [15:0]         y
);
  localparam int E = 1 << LGE;
  localparam int H = E / 2;
  localparam int MEMW = 16 * E;
  localparam int SW = 32 + LGE;
  logic [SW-1:0]       cw_sh, cw_act;
  logic [SW*(H+1)-1:0] s;
  assign s[SW-1:0] = cw_act;
  logic swap_first;
  logic swap_trigger;
  if (LAST) begin : g_last_cells
    for (genvar t = 0; t < H; t++) begin : g_cell
      if (t == 0) begin : g_first
        gemm_cellf #(.SW(SW), .KEEP_X(1'b0), .KEEP_SWAP(1'b1)) u (
          .clk(clk), .ld(ld), .w_d(w_d[32*t +: 32]), .swap_in(swap_in[t]),
          .x_in(x_in[32*t +: 32]), .s_in(s[SW*t +: SW]), .swap_out(swap_first),
          .x_out(), .s_out(s[SW*(t+1) +: SW]));
      end else begin : g_rest
        gemm_cellf #(.SW(SW), .KEEP_X(1'b0), .KEEP_SWAP(1'b0)) u (
          .clk(clk), .ld(ld), .w_d(w_d[32*t +: 32]), .swap_in(swap_in[t]),
          .x_in(x_in[32*t +: 32]), .s_in(s[SW*t +: SW]), .swap_out(),
          .x_out(), .s_out(s[SW*(t+1) +: SW]));
      end
    end
    assign swap_trigger = swap_first;
    assign swap_out = '0;
    assign x_out = '0;
    assign cx_out = '0;
  end else begin : g_live_cells
    for (genvar t = 0; t < H; t++) begin : g_cell
      gemm_cell_forward #(.SW(SW)) u (
        .clk(clk), .ld(ld), .w_d(w_d[32*t +: 32]), .swap_in(swap_in[t]),
        .x_in(x_in[32*t +: 32]), .s_in(s[SW*t +: SW]), .swap_out(swap_out[t]),
        .x_out(x_out[32*t +: 32]), .s_out(s[SW*(t+1) +: SW]));
    end
    assign swap_trigger = swap_out[0];
  end

  logic        r_sel;
  logic [SW-1:0] ip;                                                                          
  logic [47:0] d0, d1, wd;
  logic        rd0, rd1, wr0, wr1;
  logic [7:0]  ad0, ad1;
  assign ip  = s[SW*H +: SW] - cx_in;
  assign wr0 = a_rd_o & ~a_v_o[0];
  assign wr1 = a_rd_o &  a_v_o[0];
  assign rd0 = (a_rd & ~a_v[0]) | (r_rd & ~r_v[0]);
  assign rd1 = (a_rd &  a_v[0]) | (r_rd &  r_v[0]);
  assign ad0 = wr0 ? 8'(a_v_o[LGE:1]) : a_rd ? 8'(a_v[LGE:1]) : 8'(r_v[LGE:1]);
  assign ad1 = wr1 ? 8'(a_v_o[LGE:1]) : a_rd ? 8'(a_v[LGE:1]) : 8'(r_v[LGE:1]);
  assign wd  = (a_first_o ? 48'd0 : (a_v_o[0] ? d1 : d0)) + {{(48-SW){ip[SW-1]}}, ip};
  srambank_64x4x48_6t122 m0 (.clk(clk), .ADDRESS(ad0), .wd(wd), .banksel(rd0 | wr0), .read(rd0 & ~wr0),
                             .write(wr0), .dataout(d0));
  srambank_64x4x48_6t122 m1 (.clk(clk), .ADDRESS(ad1), .wd(wd), .banksel(rd1 | wr1), .read(rd1 & ~wr1),
                             .write(wr1), .dataout(d1));
  always_ff @(posedge clk) begin
    if (cld) cw_sh <= cw_d;
    if (swap_trigger) cw_act <= cw_sh;
    if (!LAST) cx_out <= cx_in;
    a_rd_o    <= a_rd;
    a_first_o <= a_first;
    a_v_o     <= a_v;
    if (r_rd) r_sel <= r_v[0];
  end
  gemm_scale sc (.clk(clk), .d0(d0), .d1(d1), .sel(r_sel), .mul(mul), .shift(shift), .zp(zp), .lo(lo), .hi(hi),
                 .y(y));
endmodule

module gemm_rowf_last_noboundary #(parameter int LGE = 2) (
  input  logic                clk,
  input  logic                ld,
  input  logic [16*(1<<LGE)-1:0] w_d,
  input  logic                cld,
  input  logic [32+LGE-1:0]   cw_d,
  input  logic [(1<<(LGE-1))-1:0] swap_in,
  input  logic [16*(1<<LGE)-1:0] x_in,
  input  logic [32+LGE-1:0]   cx_in,
  input  logic                a_rd, a_first,
  input  logic [LGE:0]        a_v,
  input  logic                r_rd,
  input  logic [LGE:0]        r_v,
  input  logic [15:0]         mul,
  input  logic [5:0]          shift,
  input  logic [15:0]         zp, lo, hi,
  output logic                a_rd_o, a_first_o,
  output logic [LGE:0]        a_v_o,
  output logic [15:0]         y
);
  localparam int E = 1 << LGE;
  localparam int H = E / 2;
  localparam int SW = 32 + LGE;
  logic [SW-1:0] cw_sh, cw_act;
  logic [SW*(H+1)-1:0] s;
  assign s[SW-1:0] = cw_act;
  logic swap_first;
  logic [47:0] d0, d1, wd;
  logic        rd0, rd1, wr0, wr1;
  logic [7:0]  ad0, ad1;
  logic        r_sel;
  logic [SW-1:0] ip;
  for (genvar t = 0; t < H; t++) begin : g_cell
    if (t == 0) begin : g_first
      gemm_cell_last_first #(.SW(SW)) u (
        .clk(clk), .ld(ld), .w_d(w_d[32*t +: 32]), .swap_in(swap_in[t]),
        .x_in(x_in[32*t +: 32]), .s_in(s[SW*t +: SW]), .swap_out(swap_first),
        .s_out(s[SW*(t+1) +: SW]));
    end else begin : g_rest
      gemm_cell_last #(.SW(SW)) u (
        .clk(clk), .ld(ld), .w_d(w_d[32*t +: 32]), .swap_in(swap_in[t]),
        .x_in(x_in[32*t +: 32]), .s_in(s[SW*t +: SW]),
        .s_out(s[SW*(t+1) +: SW]));
    end
  end
  assign ip  = s[SW*H +: SW] - cx_in;
  assign wr0 = a_rd_o & ~a_v_o[0];
  assign wr1 = a_rd_o &  a_v_o[0];
  assign rd0 = (a_rd & ~a_v[0]) | (r_rd & ~r_v[0]);
  assign rd1 = (a_rd &  a_v[0]) | (r_rd &  r_v[0]);
  assign ad0 = wr0 ? 8'(a_v_o[LGE:1]) : a_rd ? 8'(a_v[LGE:1]) : 8'(r_v[LGE:1]);
  assign ad1 = wr1 ? 8'(a_v_o[LGE:1]) : a_rd ? 8'(a_v[LGE:1]) : 8'(r_v[LGE:1]);
  assign wd  = (a_first_o ? 48'd0 : (a_v_o[0] ? d1 : d0)) + {{(48-SW){ip[SW-1]}}, ip};
  srambank_64x4x48_6t122 m0 (.clk(clk), .ADDRESS(ad0), .wd(wd), .banksel(rd0 | wr0), .read(rd0 & ~wr0),
                             .write(wr0), .dataout(d0));
  srambank_64x4x48_6t122 m1 (.clk(clk), .ADDRESS(ad1), .wd(wd), .banksel(rd1 | wr1), .read(rd1 & ~wr1),
                             .write(wr1), .dataout(d1));
  always_ff @(posedge clk) begin
    if (cld) cw_sh <= cw_d;
    if (swap_first) cw_act <= cw_sh;
    a_rd_o    <= a_rd;
    a_first_o <= a_first;
    a_v_o     <= a_v;
    if (r_rd) r_sel <= r_v[0];
  end
  gemm_scale sc (.clk(clk), .d0(d0), .d1(d1), .sel(r_sel), .mul(mul), .shift(shift), .zp(zp), .lo(lo), .hi(hi),
                 .y(y));
endmodule

                                                                                                                 
                                                                                                                   
                                                                                                                
module gemm_cell_forward #(parameter int SW = 35) (
  input logic clk, input logic ld, input logic [31:0] w_d, input logic swap_in, input logic [31:0] x_in,
  input logic [SW-1:0] s_in, output logic swap_out, output logic [31:0] x_out, output logic [SW-1:0] s_out
);
  logic [31:0] w_sh, w_act; logic [16:0] au, bu; logic [33:0] core; logic signed [47:0] p;
  assign core = au * bu;
  assign p = $signed({14'b0, core}) - ($signed({31'b0, au}) <<< 15)
           - ($signed({31'b0, bu}) <<< 15) + 48'sd1073741824;
  always_ff @(posedge clk) begin
    if (ld) w_sh <= w_d;
    if (swap_in) w_act <= w_sh;
    swap_out <= swap_in; x_out <= x_in;
    au <= {1'b0, ~w_act[15], w_act[14:0]} + {1'b0, x_in[31:16]};
    bu <= {1'b0, ~w_act[31], w_act[30:16]} + {1'b0, x_in[15:0]};
    s_out <= s_in + p[SW-1:0];
  end
endmodule

module gemm_cellf #(parameter int SW = 35, parameter bit KEEP_X = 1'b1, parameter bit KEEP_SWAP = 1'b1) (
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
  logic [16:0]        au, bu;
  logic [33:0]        core;
  logic signed [47:0] p;
  assign core = au * bu;
  assign p = $signed({14'b0, core})
           - ($signed({31'b0, au}) <<< 15)
           - ($signed({31'b0, bu}) <<< 15)
           + 48'sd1073741824;
  generate
    if (KEEP_SWAP) begin : g_keep_swap
      always_ff @(posedge clk) swap_out <= swap_in;
    end else begin : g_drop_swap
      assign swap_out = 1'b0;
    end
    if (KEEP_X) begin : g_keep_x
      always_ff @(posedge clk) x_out <= x_in;
    end else begin : g_drop_x
      assign x_out = '0;
    end
  endgenerate
  always_ff @(posedge clk) begin
    if (ld) w_sh <= w_d;
    if (swap_in) w_act <= w_sh;
    au       <= {1'b0, ~w_act[15], w_act[14:0]} + {1'b0, x_in[31:16]};
    bu       <= {1'b0, ~w_act[31], w_act[30:16]} + {1'b0, x_in[15:0]};
    s_out    <= s_in + p[SW-1:0];
  end
endmodule

                                                                                                      
                                                                                                     
                   
                                                                                           
                                                  
               
                                                                                                     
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
