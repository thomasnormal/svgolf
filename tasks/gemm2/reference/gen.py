#!/usr/bin/env python3.12
"""Generator of the `gemm2` reference designs (own code), built on gemm's module texts (tasks/gemm/reference/gen.py and
gen_fip.py: the cell, the row with its accumulator memory and output stage, the array, the skew; imported, never
copied, so that a change there is a change here).

    python3.12 tasks/gemm2/reference/gen.py par            # print one design
    python3.12 tasks/gemm2/reference/gen.py --write        # write every design and its declaration beside this file
    python3.12 tasks/gemm2/reference/gen.py --check        # the files beside this file are what --write would write

A design is one SystemVerilog file, top module `gemm2 #(LGE, LGR, LAT)`, and a declaration `<name>.json` (the cycle
formula, the data layout, the weight layout). The designs follow the hierarchy rule (README.md, "Scoring").

  par   gemm's par machine beside the one memory: per chunk of 4 E vectors, the chunk's activations read from the memory
        once into an on-chip buffer (4 E vectors x N entries, catalogue SRAM), then gemm's machine on it (E x E cells,
        the weight tile double-buffered in the cells and read from the memory one tile ahead, the vectors streamed
        through the array once per tile, the sums in the rows' accumulator memories, the output stage); after each row
        block, its results go through a staging buffer (catalogue SRAM, a chunk's piece and a row) to the memory, in
        whole rows. The data layout puts every chunk's results in the order the machine makes them. par declares gemm's
        par's ABC script (searched on the same cell, row and output stage).
  fip   the inner-product form (gemm's gen_fip.py edits) on par's gemm2 top, at chunks of 2 E vectors.
"""
import argparse
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
GEMM_REF = os.path.join(os.path.dirname(os.path.dirname(HERE)), "gemm", "reference")
if GEMM_REF not in sys.path:
    sys.path.insert(0, GEMM_REF)
import gen as gemm_gen  # noqa: E402  (gemm's generator: the module texts)
import gen_fip as gemm_fip  # noqa: E402  (gemm's fip: its modules and its edits of par's top)

# The activation buffer: a chunk's 2^LGC E vectors x N/E <= 32 segments, words of 16 E bits, in banks of the
# catalogue's 1,024-word, 64-bit block; written by the memory's beats, read by the passes, never both in a cycle.
ABUF = r"""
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
"""

# The staging buffer of the results: a row block's results of a chunk behind the last part row (at most 2^LGR - 1
# beats), in a ring of 512 or 1,024 words of 16 E bits: E/4 catalogue blocks. One access a cycle.
RBUF = r"""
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
"""

PAR_TOP = r"""
// gemm2, par: gemm's plain classical array beside the one memory (own code; generated by tasks/gemm2/reference/gen.py).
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
  localparam int DL = E + 3;                         // from a buffer read to row 0's accumulator read
  localparam int DRAIN = 2 * E + 5;                  // from a block's last buffer read to its read-out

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

  logic [E-1:0]    sk_swap;
  logic [MEMW-1:0] sk_x, ya, x_data, rb_q;

  gemm2_abuf #(.LGE(LGE), .LGC(LGC)) abuf (.clk(clk), .addr(ab_addr), .wd(ab_wd), .rd(ab_rd), .wr(ab_wr), .q(x_data));
  gemm2_rbuf #(.LGE(LGE), .RW(RW)) rbuf (.clk(clk), .addr(rb_addr), .wd(ya), .rd(rb_rd), .wr(rb_wr), .q(rb_q));
  gemm_skew #(.LGE(LGE)) skew (.clk(clk), .swap(swap), .x(x_data), .swap_o(sk_swap), .x_o(sk_x));
  gemm_array #(.LGE(LGE)) array (
    .clk(clk), .ld(ld), .w_d(wbeat), .swap(sk_swap), .x(sk_x),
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
            wave    <= 16'(E);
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
            if ((occ >> LGR) != '0 || pad_go) begin
              // the ring's whole rows (after the job's last block, its last part row: one row, its tail whatever the
              // ring holds); their words are read from the ring from now on, the request goes when the first is in
              // the queue
              wcount <= pad_go ? 32'd1 : 32'(occ >> LGR);
              wleft  <= pad_go ? 32'(R) : 32'(occ >> LGR) << LGR;
              occ    <= pad_go ? '0 : occ - ((occ >> LGR) << LGR);
              ms     <= M_WREQ;
            end else
              ms <= M_WTX;                           // no whole row yet: on to the next block
          end
        end
        M_WREQ: begin
          if (~rq_valid) begin
            if (qn != 3'd0) begin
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
"""

# the chunk: K E vectors (K = 2^LGC), the activation buffer's depth K x 32 segments; par 4 (gemm's chunk: at par's
# clock a tile's 128 beats take longer than 256 vectors' pass, not than 512), fip 2 (at fip's slower clock the larger
# buffer buys under 2 % of the time for 14 % of the area)
CHUNK = 2
PAR_CHUNK, FIP_CHUNK = 4, 2


def par_data(k=None):
    """par's data layout: chunk by chunk of K E vectors (the last one ragged), in a chunk row block by row block, in a
    block vector by vector, E entries a beat."""
    k = k or CHUNK
    return f"(b//({k}*e))*{k}*e*n + (i//e)*e*min({k}*e, batch - (b//({k}*e))*{k}*e) + (b%({k}*e))*e + i%e"


def burst(x):
    """The edges from a burst's acceptance to its x-th beat (the last), every beat taken as it comes: beat k is due at
    the first edge at or after tlat + k tbeat, the port moves one a cycle."""
    return f"max(lat+({x})-1,ceil_div(tlat+(({x})-1)*tbeat,period))"


def par_cycles(load_wave="e", depth="(2*e)", k=None):
    """par's cycles from one job_done to the next, as the declaration's formula (names n, batch, e, r, lat, period, tlat,
    tbeat), derived from the schedule (PAR_TOP):

    A job runs in chunks of m <= K e vectors. A chunk (from the edge its fetch is asked for to the edge its last write
    ends): the fetch, ceil(m nb / r) rows (`burst`), then the first tile's load (its beats wait for the loader's ready,
    two cycles after its request); per row block nb passes, one per `slot` (m vectors and an idle cycle, or the next
    tile's load: its request waits until the swap's wave is max(lat, 2) + 1 from passing, its beats until it has passed);
    between blocks the last pass, the drain, the read-out through the output stage into the ring and its pipeline
    (2m + 2e + 13, overlapping the next block's first load), then the ring's whole rows written (4 cycles and the
    burst; none when the ring holds no whole row); after the chunk's last block the same, and 2m + 2e + 14 to the next
    chunk. A row block's results are m beats: with m a multiple of r every block writes m/r rows; in a ragged last chunk
    k0 = m//r or k0 + 1 rows (n1 blocks the larger, by the telescoping sum of floor((s + m)/r)). After the job's last
    block a part row (nb batch not a multiple of r) is one more burst of one row; job_done, and 2 cycles to the next
    job's acceptance. `load_wave`: the wave's length the tile's beats wait for (fip: e//2); `depth`: the array's depth
    from a pass's last read to its read-out (fip: e + e//2 + 1)."""
    nb = "(n//e)"
    lb = "ceil_div(tlat+(e-1)*tbeat,period)"
    off = f"max(1,{load_wave}-max(lat,2))"
    load = f"max({off}+2+{lb},{off}+1+lat+e,max({off}+3,{load_wave}+1)+e)"

    def chunk(m):
        m = f"({m})"
        k0 = f"(({m})//r)"
        n1 = f"(({nb}*{m})//r-{nb}*{k0})"
        fetch = burst(f"(({m})*{nb}+r-1)//r*r")
        writes = (f"({nb}-{n1})*min({k0},1)*(4+{burst(f'{k0}*r')})"
                  f"+{n1}*(4+{burst(f'({k0}+1)*r')})")
        return (f"({fetch}+5+max(max(lat,2)+e-1,{lb})+{nb}*({nb}-1)*max(({m})+1,{load})"
                f"+({nb}-1)*(max(2*({m})+{depth}+13,{load})+2)+2*({m})+{depth}+14+{writes})")
    pad = f"min(1,({nb}*batch)%r)*(6+{burst('r')})"
    c = f"{k or CHUNK}*e"
    return f"(batch//({c}))*{chunk(c)}+min(batch%({c}),1)*{chunk(f'batch%({c})')}+{pad}+2"


def top_text(k=None):
    """par's gemm2 top at a chunk of K E vectors."""
    k = k or CHUNK
    lgc = {2: 1, 4: 2}[k]
    return PAR_TOP.replace("localparam int LGC = 1;", f"localparam int LGC = {lgc};").replace("2 E vectors", f"{k} E vectors")


def par_text():
    return "\n".join(s.strip("\n") + "\n" for s in (top_text(PAR_CHUNK), ABUF, RBUF, gemm_gen.SKEW, gemm_gen.ARRAY, gemm_gen.ROW,
                                                     gemm_gen.CELL, gemm_gen.SCALE))


# fip: gemm's edits of par's top (gen_fip.TOP_EDITS), on par's gemm2 top. Three of them name lines that the
# activation buffer's read (one cycle more than gemm's store) moved by one cycle; the others apply as they stand.
FIP_EDITS = [
    ("// gemm2, par: gemm's plain classical array beside the one memory (own code; generated by "
     "tasks/gemm2/reference/gen.py).\n//\n",
     "// gemm2, fip: gemm's inner-product form beside the one memory (own code; generated by "
     "tasks/gemm2/reference/gen.py).\n//\n" + gemm_fip.TOP_EDITS[0][1].split("\n//\n", 1)[1]),
    ("localparam int DL = E + 3;   ", "localparam int DL = E / 2 + 4;"),
    ("localparam int DRAIN = 2 * E + 5;    ", "localparam int DRAIN = 3 * (E / 2) + 6;"),
    *gemm_fip.TOP_EDITS[3:7],
    ("wave    <= 16'(E);", "wave    <= 16'(E / 2);"),
]
if [e[0][:11] for e in gemm_fip.TOP_EDITS[3:7]] != ["\n\n  // ----", "  logic [E-", "  gemm_skew", "    if (rd_"]:
    raise SystemExit("gen.py: gemm's fip edits are not the ones this generator takes over (gen_fip.TOP_EDITS)")


def fip_text():
    text = top_text(FIP_CHUNK)
    for old, new in FIP_EDITS:
        if text.count(old) != 1:
            raise SystemExit(f"gen.py: the text to edit is not in par's gemm2 top exactly once: {old[:60]!r}")
        text = text.replace(old, new)
    parts = (text, ABUF, RBUF, gemm_fip.SKEWP, gemm_fip.WCORR, gemm_fip.SUM, gemm_fip.ARRAYF, gemm_fip.ROWF,
             gemm_fip.CELLF, gemm_gen.SCALE)
    return "\n".join(s.strip("\n") + "\n" for s in parts)


def designs():
    """{name: (text function, declaration function)}."""
    return {"par": (par_text, lambda: {"cycles": par_cycles(k=PAR_CHUNK), "data": par_data(PAR_CHUNK), "weights": None,
                                       "abc_script": gemm_gen.PAR_ABC_SCRIPT}),
            "fip": (fip_text, lambda: {"cycles": par_cycles(load_wave="(e//2)", depth="(e+e//2+1)", k=FIP_CHUNK),
                                       "data": par_data(FIP_CHUNK), "weights": None})}


def design_text(name):
    return designs()[name][0]()


def declare_text(name):
    return json.dumps(designs()[name][1](), indent=1) + "\n"


def files(names=None):
    out = {}
    for name in names or designs():
        out[f"{name}.sv"] = design_text(name)
        out[f"{name}.json"] = declare_text(name)
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("design", nargs="?", choices=sorted(designs()))
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args(argv)
    if args.write or args.check:
        bad = []
        with open(os.path.join(os.path.dirname(HERE), "task.json")) as fh:
            listed = [os.path.basename(e["sv"])[:-3] for e in json.load(fh)["entries"] if "player" not in e]
        for name, text in sorted(files([n for n in listed if n in designs()] or None).items()):
            path = os.path.join(HERE, name)
            if args.write:
                with open(path, "w") as fh:
                    fh.write(text)
            elif not os.path.isfile(path) or open(path).read() != text:
                bad.append(name)
        if bad:
            print("gen.py --check: not what the generator writes: " + ", ".join(bad), file=sys.stderr)
            return 1
        print(f"gen.py: {len(files([n for n in listed if n in designs()] or None))} files "
              f"{'written' if args.write else 'ok'}")
        return 0
    if not args.design:
        ap.error("name a design, or --write / --check")
    sys.stdout.write(design_text(args.design))
    return 0


if __name__ == "__main__":
    sys.exit(main())
