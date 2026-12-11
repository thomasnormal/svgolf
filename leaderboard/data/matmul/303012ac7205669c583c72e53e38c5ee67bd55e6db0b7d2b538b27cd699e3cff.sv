// Carry-save matmul, 4 values of k per cycle. Per output entry (i, j) and chunk c (k = 4c .. 4c+3; B is padded
// with 3 zero rows and A with 3 zero entries, so k >= N adds nothing):
//   leaf (g, kk), g < 8, kk < 4: when W <= 8 the bit-plane g of a = A[i][4c+kk] AND b = B[4c+kk][j], a W-bit field
//   with its top bit flipped (and every bit inverted for the sign plane g = W-1), shifted by g; zero for g >= W.
//   The flips are corrected by one constant K = 4 * 2^(W-1) * (2 - 2^W) mod 2^PW. When W > 8 the leaf (0, kk) is
//   the whole product sext(a) * sext(b) and every other leaf is zero (K = 0).
//   Four levels of 4:2 steps (u, v: the first 3:2 step; the second gives rows 2q, 2q+1) reduce 32 rows to two,
//   registered as r0, r1 at the edge that samples the chunk; at the next edge sm = r0 + r1 + K (one 3:2 step, one
//   adder) is sign-extended into C. PW = 2W + 2 bits hold a chunk's exact sum.
// ceil(N/4) chunks, then done: latency ceil(N/4), 1 at N = 4.
// Built on record f3d94dfa1c6a (casper-hansen): the two-edge handshake (the final add on the edge after the last
// chunk), the control process, four-k chunks over operand shift registers with A and B padded.
module matmul #(parameter int N = 4, parameter int W = 8, parameter int AccW = 32) (
  input  logic                 clk, rst,
  input  logic                 start,
  input  logic [N*N*W-1:0]     A, B,
  output logic                 done,
  output logic [N*N*AccW-1:0]  C
);
  localparam int PW = 2*W + 2;

  logic [31:0]            k;
  logic                   busy, drain;
  logic [(N*N+3)*W-1:0]   a_sh, sa;
  logic [(N*N+3*N)*W-1:0] b_sh, sb;
  logic [N*N*32*PW-1:0]   t0;
  logic [N*N*8*PW-1:0]    u1, v1, t2;
  logic [N*N*16*PW-1:0]   t1;
  logic [N*N*4*PW-1:0]    u2, v2, t3;
  logic [N*N*2*PW-1:0]    u3, v3, t4;
  logic [N*N*PW-1:0]      u4, v4, r0, r1, sm;

  // the operands of the chunk an edge samples: the inputs at a start (always, when one chunk is all), else the
  // shift registers
  assign sa = (start || (N <= 4)) ? {{(3*W){1'b0}}, A} : a_sh;
  assign sb = (start || (N <= 4)) ? {{(3*N*W){1'b0}}, B} : b_sh;

  always_ff @(posedge clk)
    if (rst) begin
      busy  <= 1'b0;
      drain <= 1'b0;
      done  <= 1'b0;
      k     <= 32'd0;
    end else if (start) begin
      done <= 1'b0;
      k    <= 32'd4;
      if (N <= 4) begin
        busy  <= 1'b0;
        drain <= 1'b1;
      end else begin
        busy  <= 1'b1;
        drain <= 1'b0;
      end
    end else if (busy && (N > 4)) begin
      k <= k + 32'd4;
      if (k + 32'd4 >= N) begin
        busy  <= 1'b0;
        drain <= 1'b1;
      end
    end else if (drain) begin
      drain <= 1'b0;
      done  <= 1'b1;
    end

  always_ff @(posedge clk) begin
    a_sh <= (sa >> (2*W)) >> (2*W);
    b_sh <= (sb >> (2*N*W)) >> (2*N*W);
  end

  for (genvar i = 0; i < N; i++) begin : g_row
    for (genvar j = 0; j < N; j++) begin : g_col
      for (genvar g = 0; g < 8; g++) begin : g_grp
        for (genvar kk = 0; kk < 4; kk++) begin : g_kk
          assign t0[((i*N+j)*32 + g*4 + kk)*PW +: PW] =
            (W <= 8)
            ? ((g < W) ? ({{(PW-W){1'b0}}, ({W{(|({{(PW-W){1'b0}}, sa[(i*N + kk)*W +: W]} & ({{(PW-1){1'b0}}, 1'b1} << g)))}} & sb[(kk*N + j)*W +: W]) ^ {W{g == W-1}} ^ ~({W{1'b1}} >> 1)} << g) : {PW{1'b0}})
            : ((g == 0) ? ({{(PW-W){sa[(i*N + kk)*W + W-1]}}, sa[(i*N + kk)*W +: W]} * {{(PW-W){sb[(kk*N + j)*W + W-1]}}, sb[(kk*N + j)*W +: W]}) : {PW{1'b0}});
        end
      end
      for (genvar q = 0; q < 8; q++) begin : g_lv1
        assign u1[((i*N+j)*8 + q)*PW +: PW] = t0[((i*N+j)*32 + q*4 + 0)*PW +: PW] ^ t0[((i*N+j)*32 + q*4 + 1)*PW +: PW] ^ t0[((i*N+j)*32 + q*4 + 2)*PW +: PW];
        assign v1[((i*N+j)*8 + q)*PW +: PW] = ((t0[((i*N+j)*32 + q*4 + 0)*PW +: PW] & t0[((i*N+j)*32 + q*4 + 1)*PW +: PW]) | (t0[((i*N+j)*32 + q*4 + 0)*PW +: PW] & t0[((i*N+j)*32 + q*4 + 2)*PW +: PW]) | (t0[((i*N+j)*32 + q*4 + 1)*PW +: PW] & t0[((i*N+j)*32 + q*4 + 2)*PW +: PW])) << 1;
        assign t1[((i*N+j)*16 + q*2)*PW +: PW] = u1[((i*N+j)*8 + q)*PW +: PW] ^ v1[((i*N+j)*8 + q)*PW +: PW] ^ t0[((i*N+j)*32 + q*4 + 3)*PW +: PW];
        assign t1[((i*N+j)*16 + q*2 + 1)*PW +: PW] = ((u1[((i*N+j)*8 + q)*PW +: PW] & v1[((i*N+j)*8 + q)*PW +: PW]) | (u1[((i*N+j)*8 + q)*PW +: PW] & t0[((i*N+j)*32 + q*4 + 3)*PW +: PW]) | (v1[((i*N+j)*8 + q)*PW +: PW] & t0[((i*N+j)*32 + q*4 + 3)*PW +: PW])) << 1;
      end
      for (genvar q = 0; q < 4; q++) begin : g_lv2
        assign u2[((i*N+j)*4 + q)*PW +: PW] = t1[((i*N+j)*16 + q*4 + 0)*PW +: PW] ^ t1[((i*N+j)*16 + q*4 + 1)*PW +: PW] ^ t1[((i*N+j)*16 + q*4 + 2)*PW +: PW];
        assign v2[((i*N+j)*4 + q)*PW +: PW] = ((t1[((i*N+j)*16 + q*4 + 0)*PW +: PW] & t1[((i*N+j)*16 + q*4 + 1)*PW +: PW]) | (t1[((i*N+j)*16 + q*4 + 0)*PW +: PW] & t1[((i*N+j)*16 + q*4 + 2)*PW +: PW]) | (t1[((i*N+j)*16 + q*4 + 1)*PW +: PW] & t1[((i*N+j)*16 + q*4 + 2)*PW +: PW])) << 1;
        assign t2[((i*N+j)*8 + q*2)*PW +: PW] = u2[((i*N+j)*4 + q)*PW +: PW] ^ v2[((i*N+j)*4 + q)*PW +: PW] ^ t1[((i*N+j)*16 + q*4 + 3)*PW +: PW];
        assign t2[((i*N+j)*8 + q*2 + 1)*PW +: PW] = ((u2[((i*N+j)*4 + q)*PW +: PW] & v2[((i*N+j)*4 + q)*PW +: PW]) | (u2[((i*N+j)*4 + q)*PW +: PW] & t1[((i*N+j)*16 + q*4 + 3)*PW +: PW]) | (v2[((i*N+j)*4 + q)*PW +: PW] & t1[((i*N+j)*16 + q*4 + 3)*PW +: PW])) << 1;
      end
      for (genvar q = 0; q < 2; q++) begin : g_lv3
        assign u3[((i*N+j)*2 + q)*PW +: PW] = t2[((i*N+j)*8 + q*4 + 0)*PW +: PW] ^ t2[((i*N+j)*8 + q*4 + 1)*PW +: PW] ^ t2[((i*N+j)*8 + q*4 + 2)*PW +: PW];
        assign v3[((i*N+j)*2 + q)*PW +: PW] = ((t2[((i*N+j)*8 + q*4 + 0)*PW +: PW] & t2[((i*N+j)*8 + q*4 + 1)*PW +: PW]) | (t2[((i*N+j)*8 + q*4 + 0)*PW +: PW] & t2[((i*N+j)*8 + q*4 + 2)*PW +: PW]) | (t2[((i*N+j)*8 + q*4 + 1)*PW +: PW] & t2[((i*N+j)*8 + q*4 + 2)*PW +: PW])) << 1;
        assign t3[((i*N+j)*4 + q*2)*PW +: PW] = u3[((i*N+j)*2 + q)*PW +: PW] ^ v3[((i*N+j)*2 + q)*PW +: PW] ^ t2[((i*N+j)*8 + q*4 + 3)*PW +: PW];
        assign t3[((i*N+j)*4 + q*2 + 1)*PW +: PW] = ((u3[((i*N+j)*2 + q)*PW +: PW] & v3[((i*N+j)*2 + q)*PW +: PW]) | (u3[((i*N+j)*2 + q)*PW +: PW] & t2[((i*N+j)*8 + q*4 + 3)*PW +: PW]) | (v3[((i*N+j)*2 + q)*PW +: PW] & t2[((i*N+j)*8 + q*4 + 3)*PW +: PW])) << 1;
      end
      for (genvar q = 0; q < 1; q++) begin : g_lv4
        assign u4[((i*N+j)*1 + q)*PW +: PW] = t3[((i*N+j)*4 + q*4 + 0)*PW +: PW] ^ t3[((i*N+j)*4 + q*4 + 1)*PW +: PW] ^ t3[((i*N+j)*4 + q*4 + 2)*PW +: PW];
        assign v4[((i*N+j)*1 + q)*PW +: PW] = ((t3[((i*N+j)*4 + q*4 + 0)*PW +: PW] & t3[((i*N+j)*4 + q*4 + 1)*PW +: PW]) | (t3[((i*N+j)*4 + q*4 + 0)*PW +: PW] & t3[((i*N+j)*4 + q*4 + 2)*PW +: PW]) | (t3[((i*N+j)*4 + q*4 + 1)*PW +: PW] & t3[((i*N+j)*4 + q*4 + 2)*PW +: PW])) << 1;
        assign t4[((i*N+j)*2 + q*2)*PW +: PW] = u4[((i*N+j)*1 + q)*PW +: PW] ^ v4[((i*N+j)*1 + q)*PW +: PW] ^ t3[((i*N+j)*4 + q*4 + 3)*PW +: PW];
        assign t4[((i*N+j)*2 + q*2 + 1)*PW +: PW] = ((u4[((i*N+j)*1 + q)*PW +: PW] & v4[((i*N+j)*1 + q)*PW +: PW]) | (u4[((i*N+j)*1 + q)*PW +: PW] & t3[((i*N+j)*4 + q*4 + 3)*PW +: PW]) | (v4[((i*N+j)*1 + q)*PW +: PW] & t3[((i*N+j)*4 + q*4 + 3)*PW +: PW])) << 1;
      end
      always_ff @(posedge clk) begin
        r0[(i*N+j)*PW +: PW] <= t4[(i*N+j)*2*PW +: PW];
        r1[(i*N+j)*PW +: PW] <= t4[((i*N+j)*2 + 1)*PW +: PW];
      end
      // the chunk's sum r0 + r1 + K: one 3:2 step, then one adder (K is PW+1 bits, cut to PW)
      assign sm[(i*N+j)*PW +: PW] = (r0[(i*N+j)*PW +: PW] ^ r1[(i*N+j)*PW +: PW] ^ ((W <= 8) ? (((({{PW{1'b0}}, 1'b1} << W) - (({{PW{1'b0}}, 1'b1} << (W-1)) << W)) << 2)) : {(PW+1){1'b0}}))
          + (((r0[(i*N+j)*PW +: PW] & r1[(i*N+j)*PW +: PW]) | (r0[(i*N+j)*PW +: PW] & ((W <= 8) ? (((({{PW{1'b0}}, 1'b1} << W) - (({{PW{1'b0}}, 1'b1} << (W-1)) << W)) << 2)) : {(PW+1){1'b0}})) | (r1[(i*N+j)*PW +: PW] & ((W <= 8) ? (((({{PW{1'b0}}, 1'b1} << W) - (({{PW{1'b0}}, 1'b1} << (W-1)) << W)) << 2)) : {(PW+1){1'b0}}))) << 1);
      always_ff @(posedge clk)
        if (start && (N > 4))
          C[(i*N+j)*AccW +: AccW] <= '0;
        else if (busy && (N > 4))
          C[(i*N+j)*AccW +: AccW] <= C[(i*N+j)*AccW +: AccW] + {{AccW{sm[(i*N+j)*PW + PW-1]}}, sm[(i*N+j)*PW +: PW]};
        else if (drain) begin
          if (N <= 4)
            C[(i*N+j)*AccW +: AccW] <= {{AccW{sm[(i*N+j)*PW + PW-1]}}, sm[(i*N+j)*PW +: PW]};
          else
            C[(i*N+j)*AccW +: AccW] <= C[(i*N+j)*AccW +: AccW] + {{AccW{sm[(i*N+j)*PW + PW-1]}}, sm[(i*N+j)*PW +: PW]};
        end
    end
  end
endmodule
