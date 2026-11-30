// svGolf task `add` — play/add/n2
// Parametric hybrid carry-select head (H = N/4) + 9-bit CLA middle blocks with free
// midpoint carry tap at bit 5 (Q = (N - H)/9) + ripple tail (R = (N - H)%9), for every N >= 1.
// At N = 16 this gives a [4, 9, 3] partition with the 9-bit middle block tapped at bit 5
// directly from the already-computed prefix bg[j][5] and bp[j][5] (depth 18 vs 33).
module add_n #(parameter int N = 16) (
  input  logic [N-1:0] a, b,
  input  logic         cin,
  output logic [N-1:0] s,
  output logic         cout
);
  localparam integer H = N / 4;
  localparam integer Q = (N - H) / 9;
  localparam integer R = (N - H) % 9;

  logic [N-1:0] p, g;
  logic [H:0] c0, c1, ch;
  logic [Q:0][9:0] bg, bp;
  logic [Q:0][8:0] cm;
  logic [Q:0] cb;
  logic [R:0] ct;

  genvar i, j, t;

  assign c0[0] = 1'b0;
  assign c1[0] = 1'b1;
  assign ch[H] = 1'b0;
  assign cb[0] = cin ? c1[H] : c0[H];
  assign bg[Q] = 10'b0;
  assign bp[Q] = 10'b0;
  assign cm[Q] = 9'b0;
  assign ct[0] = cb[Q];
  assign cout  = ct[R];

  generate
    for (i = 0; i < N; i++) begin : g_pg
      assign p[i] = a[i] ^ b[i];
      assign g[i] = a[i] & b[i];
    end
    for (t = 0; t < H; t++) begin : g_head
      assign c0[t+1] = g[t] | (p[t] & c0[t]);
      assign c1[t+1] = g[t] | (p[t] & c1[t]);
      assign ch[t]   = cin ? c1[t] : c0[t];
      assign s[t]    = p[t] ^ ch[t];
    end
    for (j = 0; j < Q; j++) begin : g_mid
      assign bg[j][0] = 1'b0;
      for (t = 0; t < 9; t++) begin : g_bg
        assign bg[j][t+1] = p[H + 9*j + t] ? bg[j][t] : g[H + 9*j + t];
      end
      assign bp[j][0] = 1'b1;
      for (t = 0; t < 9; t++) begin : g_bp
        assign bp[j][t+1] = bp[j][t] & p[H + 9*j + t];
      end
      assign cb[j+1] = bg[j][9] | (bp[j][9] & cb[j]);
      assign cm[j][0] = cb[j];
      for (t = 0; t < 4; t++) begin : g_cm_0
        assign cm[j][t+1] = g[H + 9*j + t] | (p[H + 9*j + t] & cm[j][t]);
      end
      assign cm[j][5] = bp[j][5] ? cb[j] : bg[j][5];
      for (t = 5; t < 8; t++) begin : g_cm_1
        assign cm[j][t+1] = g[H + 9*j + t] | (p[H + 9*j + t] & cm[j][t]);
      end
      for (t = 0; t < 9; t++) begin : g_sm
        assign s[H + 9*j + t] = p[H + 9*j + t] ^ cm[j][t];
      end
    end
    for (t = 0; t < R; t++) begin : g_tail
      assign ct[t+1] = g[H + 9*Q + t] | (p[H + 9*Q + t] & ct[t]);
      assign s[H + 9*Q + t] = p[H + 9*Q + t] ^ ct[t];
    end
  endgenerate
endmodule
