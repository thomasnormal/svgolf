// svGolf task `mul` — play/mul/n1
// Builds on `late-carry` (7d6d9bd9da7a): keeps the exact parametric H = (N+1)/2 two-row-leaf
// 4:2 carry-save binary-heap tree, and replaces its 2N-bit ripple-carry final adder with a
// parametric hybrid adder:
//   - lower L = N - N/16 bits: late-carry ripple (runs in parallel with the upper tree columns),
//   - middle Q = (2N - L - 1)/6 blocks of 6 bits: mux carry-lookahead bypass blocks,
//   - upper T = 2N - L - 6Q bits: late-carry ripple tail.
// At N = 16: L = 15, Q = 2 blocks of 6, T = 5.
module mul_n #(parameter int N = 16) (
  input  logic [N-1:0]   a, b,
  output logic [2*N-1:0] p
);
  localparam integer H = (N + 1) / 2;
  localparam integer L = N - N / 16;
  localparam integer Q = (2 * N - L - 1) / 6;
  localparam integer T = 2 * N - L - 6 * Q;

  logic [4*N-2:0]          ae;
  logic [2*H:0]            bb;
  logic [2*H-2:0][2*N-1:0] S, C;
  logic [H-1:0][2*N-1:0]   X, Y;
  logic [L:0]              R;
  logic [2*N-1:0]          fp;
  logic [Q:0][6:0]         bg;
  logic [Q:0]              bp;
  logic [Q:0][5:0]         cm;
  logic [Q:0]              cb;
  logic [T:0]              ct;

  assign ae[2*N-2:0]     = '0;
  assign ae[3*N-2:2*N-1] = a;
  assign ae[4*N-2:3*N-1] = '0;
  assign bb[N-1:0]       = b;
  assign bb[2*H:N]       = '0;
  assign X[H-1]          = '0;
  assign Y[H-1]          = '0;
  assign R[0]            = 1'b0;
  assign cb[0]           = R[L];
  assign bg[Q]           = 7'b0;
  assign bp[Q]           = 1'b0;
  assign cm[Q]           = 6'b0;
  assign ct[0]           = cb[Q];

  genvar j, k, c, t;
  generate
    for (j = 0; j < H; j++) begin : g_leaf
      for (c = 0; c < 2*N; c++) begin : g_lc
        assign S[H-1+j][c] = bb[2*j] & ae[c + 2*N - 1 - 2*j];
        assign C[H-1+j][c] = ae[c + 2*N - 2 - 2*j] & bb[2*j+1];
      end
    end
    for (k = 0; k < H-1; k++) begin : g_node
      assign Y[k][0] = 1'b0;
      assign C[k][0] = 1'b0;
      for (c = 0; c < 2*N; c++) begin : g_col
        assign X[k][c] = (S[2*k+2][c] ^ C[2*k+1][c]) ^ S[2*k+1][c];
        assign S[k][c] = (X[k][c] ^ C[2*k+2][c]) ^ Y[k][c];
      end
      for (c = 0; c < 2*N-1; c++) begin : g_car
        assign Y[k][c+1] = (S[2*k+2][c] ^ C[2*k+1][c]) ? S[2*k+1][c] : C[2*k+1][c];
        assign C[k][c+1] = (Y[k][c] ^ C[2*k+2][c]) ? X[k][c] : C[2*k+2][c];
      end
    end
    for (c = 0; c < 2*N; c++) begin : g_fpg
      assign fp[c] = S[0][c] ^ C[0][c];
    end
    for (c = 0; c < L; c++) begin : g_fin_lo
      assign p[c]   = S[0][c] ^ (C[0][c] ^ R[c]);
      assign R[c+1] = (C[0][c] ^ S[0][c]) ? R[c] : S[0][c];
    end
    for (j = 0; j < Q; j++) begin : g_cla
      assign bg[j][0] = 1'b0;
      assign bp[j] = (((fp[L + 6*j + 0] & fp[L + 6*j + 1]) & (fp[L + 6*j + 2] & fp[L + 6*j + 3])) & (fp[L + 6*j + 4] & fp[L + 6*j + 5]));
      for (t = 0; t < 6; t++) begin : g_bg
        assign bg[j][t+1] = fp[L + 6*j + t] ? bg[j][t] : S[0][L + 6*j + t];
      end
      assign cb[j+1] = bp[j] ? cb[j] : bg[j][6];
      assign cm[j][0] = cb[j];
      for (t = 0; t < 5; t++) begin : g_cm
        assign cm[j][t+1] = fp[L + 6*j + t] ? cm[j][t] : S[0][L + 6*j + t];
      end
      for (t = 0; t < 6; t++) begin : g_sm
        assign p[L + 6*j + t] = S[0][L + 6*j + t] ^ (C[0][L + 6*j + t] ^ cm[j][t]);
      end
    end
    for (t = 0; t < T; t++) begin : g_fin_hi
      assign p[L + 6*Q + t] = S[0][L + 6*Q + t] ^ (C[0][L + 6*Q + t] ^ ct[t]);
      assign ct[t+1] = (C[0][L + 6*Q + t] ^ S[0][L + 6*Q + t]) ? ct[t] : S[0][L + 6*Q + t];
    end
  endgenerate
endmodule
