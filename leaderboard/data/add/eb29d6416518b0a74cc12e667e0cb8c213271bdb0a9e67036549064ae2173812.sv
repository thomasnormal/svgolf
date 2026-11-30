// svGolf task `add` — play/add/n1
// Parametric hybrid carry-select head (H = N/5) + 8-bit carry-lookahead middle blocks
// (Q = (N - H)/8) + ripple tail (R = (N - H)%8), for every N >= 1.
// At N = 16 this gives a [3, 8, 5] partition: a 3-bit carry-select head (retaining the
// late-cin mux advantage of select-six), one 8-bit CLA bypass block, and a 5-bit ripple tail.
module add_n #(parameter int N = 16) (
  input  logic [N-1:0] a, b,
  input  logic         cin,
  output logic [N-1:0] s,
  output logic         cout
);
  localparam integer H = N / 5;
  localparam integer Q = (N - H) / 8;
  localparam integer R = (N - H) % 8;

  logic [N-1:0] p, g;
  logic [H:0] c0, c1, ch;
  logic [Q:0][8:0] bg;
  logic [Q:0][8-1:0] cm;
  logic [Q:0][8:0] bp;
  logic [Q:0] cb;
  logic [R:0] ct;

  genvar i, j, t;

  assign c0[0] = 1'b0;
  assign c1[0] = 1'b1;
  assign ch[H] = 1'b0;
  assign cb[0] = cin ? c1[H] : c0[H];
  assign bg[Q] = 9'b0;
  assign cm[Q] = 8'b0;
  assign bp[Q] = 9'b0;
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
      for (t = 0; t < 8; t++) begin : g_bg
        assign bg[j][t+1] = g[H + 8*j + t] | (p[H + 8*j + t] & bg[j][t]);
      end
      assign bp[j][0] = 1'b1;
      for (t = 0; t < 8; t++) begin : g_bp
        assign bp[j][t+1] = bp[j][t] & p[H + 8*j + t];
      end
      assign cb[j+1] = bg[j][8] | (bp[j][8] & cb[j]);
      assign cm[j][0] = cb[j];
      for (t = 0; t < 8 - 1; t++) begin : g_cm
        assign cm[j][t+1] = g[H + 8*j + t] | (p[H + 8*j + t] & cm[j][t]);
      end
      for (t = 0; t < 8; t++) begin : g_sm
        assign s[H + 8*j + t] = p[H + 8*j + t] ^ cm[j][t];
      end
    end
    for (t = 0; t < R; t++) begin : g_tail
      assign ct[t+1] = g[H + 8*Q + t] | (p[H + 8*Q + t] & ct[t]);
      assign s[H + 8*Q + t] = p[H + 8*Q + t] ^ ct[t];
    end
  endgenerate
endmodule
