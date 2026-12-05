// A small, slow and correct `gemm2` for the environment's own tests (tests/gemm2/test_gemm2.py); not an entry. Its
// declaration: data null (b*n + i, vector by vector), weights {"where": "i*n + j"} (the plain row-major matrix).
//
// Row by row of the results region, word by word: word p is result (i, b) with i = p mod N and b = p div N; its sum is
// taken beat by beat over W's row i and X's vector b, each beat fetched as the memory row that holds it (a request of
// one row, its 2^LGR beats taken, the wanted one kept), E products a beat; then the output stage; the row is written
// when its words are done (a last row's padding words as zeros), and job_done follows the job's last write. Its
// schedule depends on the job's size and the memory's timing only. Every output is a register.
//
// One fault at a time, for the tests (+define+...):
//   TOY_WRONG_RESULT     the results at i = 1 are one off
//   TOY_WRONG_ROW        results row 0 is written to row 1 (with two rows or more), so row 0 is never written
//   TOY_READ_UNWRITTEN   every sum starts from the result's own word, read from the results region before that row is
//                        written (as if it held zero): what the row holds comes in
//   TOY_WRITE_IN_READ    wd_valid raised for a cycle during a read burst
//   TOY_DATA_DEP         an idle cycle after a weight beat whose first entry is 0 (the schedule reads the data)
// and one variant that is right: TOY_REWRITE writes every row twice, first its words inverted, then right (result rows
// are ordinary memory: the last write counts).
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
  // the package's structs, under the names this test design was written with
  logic [3:0]  job_lgn;
  logic [15:0] job_batch, job_mul, job_zp, job_lo, job_hi;
  logic [5:0]  job_shift;
  logic        rq_write;
  logic [1:0]  rq_region;
  logic [31:0] rq_row, rq_count;
  assign {job_lgn, job_batch, job_mul, job_shift, job_zp, job_lo, job_hi} = job;
  assign rq = {rq_write, rq_region, rq_row, rq_count};
  localparam int E = 1 << LGE;
  localparam int R = 1 << LGR;
  localparam int MEMW = 16 * E;
  localparam int RW = E * R;                 // words a memory row

  localparam logic [3:0] S_IDLE = 4'd0, S_WORD = 4'd1, S_REQ = 4'd2, S_RECV = 4'd3, S_MAC = 4'd4, S_OUT = 4'd5,
                         S_WREQ = 4'd6, S_WSEND = 4'd7, S_DONE = 4'd8, S_WAIT = 4'd9;
  logic [3:0]  st;
  logic [3:0]  lgn;
  logic [15:0] batch, mul, zp, lo, hi;
  logic [5:0]  shift;
  logic [31:0] total, rrows, row, w, jb, nbeats, want, k, wi, wb, p;
  logic [1:0]  which;                        // the beat being fetched: 0 weights, 1 activations, 2 results
  logic [MEMW-1:0] wreg, xreg, rreg;
  logic signed [63:0] acc, s, prod, rnd, v;
  logic [15:0] y;
  logic [15:0] rowbuf [0:RW-1];
  logic [MEMW-1:0] beat;
  logic        again;                        // (TOY_REWRITE) the row's second, right write

  function automatic logic [MEMW-1:0] row_beat(input logic [31:0] kk);
    logic [MEMW-1:0] b;
    for (int m = 0; m < E; m++) b[16*m +: 16] = rowbuf[kk * E + m];
    return b;
  endfunction

  always_ff @(posedge clk) begin
    if (rst) begin
      st <= S_IDLE; job_ready <= 1'b0; job_done <= 1'b0; rq_valid <= 1'b0; rq_write <= 1'b0; rq_region <= 2'd0;
      rq_row <= 32'd0; rq_count <= 32'd0; rd_ready <= 1'b0; wd_valid <= 1'b0; wd_data <= '0;
      lgn <= 4'd0; batch <= 16'd0; mul <= 16'd0; zp <= 16'd0; lo <= 16'd0; hi <= 16'd0; shift <= 6'd0;
      total <= 32'd0; rrows <= 32'd0; row <= 32'd0; w <= 32'd0; jb <= 32'd0; nbeats <= 32'd0; want <= 32'd0;
      k <= 32'd0; wi <= 32'd0; wb <= 32'd0; which <= 2'd0; acc <= 64'sd0; wreg <= '0; xreg <= '0; rreg <= '0;
      again <= 1'b0;
    end else begin
      job_done <= 1'b0;
      case (st)
        S_IDLE: begin
          job_ready <= 1'b1;
          if (job_valid && job_ready) begin
            job_ready <= 1'b0;
            lgn <= job_lgn; batch <= job_batch; mul <= job_mul; shift <= job_shift; zp <= job_zp; lo <= job_lo;
            hi <= job_hi;
            total <= {16'd0, job_batch} << job_lgn;
            nbeats <= 32'd1 << (job_lgn - 4'(LGE));
            rrows <= ((({16'd0, job_batch} << job_lgn) >> LGE) + 32'(R - 1)) >> LGR;
            row <= 32'd0; w <= 32'd0;
            st <= S_WORD;
          end
        end
        S_WORD: begin
          p = row * 32'(RW) + w;
          if (p >= total) begin                                 // a last row's padding word
            rowbuf[w] <= 16'd0;
            if (w + 32'd1 == 32'(RW)) begin
              st <= S_WREQ;
              rq_valid <= 1'b1; rq_write <= 1'b1; rq_region <= 2'd2; rq_count <= 32'd1;
`ifdef TOY_WRONG_ROW
              rq_row <= (row == 32'd0 && rrows > 32'd1) ? 32'd1 : row;
`else
              rq_row <= row;
`endif
            end else w <= w + 32'd1;
          end else begin
            wi <= p & ((32'd1 << lgn) - 32'd1);
            wb <= p >> lgn;
            jb <= 32'd0;
            acc <= 64'sd0;
`ifdef TOY_READ_UNWRITTEN
            which <= 2'd2;
            want = row * 32'(R) + (w >> LGE);
`else
            which <= 2'd0;
            want = ((p & ((32'd1 << lgn) - 32'd1)) << lgn) >> LGE;
`endif
            rq_valid <= 1'b1; rq_write <= 1'b0; rq_count <= 32'd1; rq_row <= want >> LGR;
`ifdef TOY_READ_UNWRITTEN
            rq_region <= 2'd2;
`else
            rq_region <= 2'd0;
`endif
            st <= S_REQ;
          end
        end
        S_REQ: if (rq_valid && rq_ready) begin
          rq_valid <= 1'b0;
          rd_ready <= 1'b1;
          k <= 32'd0;
          st <= S_RECV;
        end
        S_RECV: begin
`ifdef TOY_WRITE_IN_READ
          wd_valid <= (k == 32'd0) && !wd_valid;
`endif
          if (rd_valid && rd_ready) begin
            if (k == (want & 32'(R - 1))) begin
              if (which == 2'd0) wreg <= rd_data;
              else if (which == 2'd1) xreg <= rd_data;
              else rreg <= rd_data;
            end
            k <= k + 32'd1;
            if (k + 32'd1 == 32'(R)) begin
              rd_ready <= 1'b0;
              st <= S_MAC;
            end
          end
        end
        S_WAIT: begin                                           // (TOY_DATA_DEP) the idle cycle, then the X beat
          want = ((wb << lgn) >> LGE) + jb;
          which <= 2'd1;
          rq_valid <= 1'b1; rq_write <= 1'b0; rq_region <= 2'd1; rq_count <= 32'd1; rq_row <= want >> LGR;
          st <= S_REQ;
        end
        S_MAC: begin
`ifdef TOY_WRITE_IN_READ
          wd_valid <= 1'b0;
`endif
          if (which == 2'd2) begin                              // the result's own word, as the sum's start
            acc <= $signed({48'd0, rreg[16 * w[LGE-1:0] +: 16]});
            which <= 2'd0;
            want = (wi << lgn) >> LGE;
            rq_valid <= 1'b1; rq_write <= 1'b0; rq_region <= 2'd0; rq_count <= 32'd1; rq_row <= want >> LGR;
            st <= S_REQ;
          end else if (which == 2'd0) begin                     // a weight beat: now the activations' beat
`ifdef TOY_DATA_DEP
            if (wreg[15:0] == 16'd0) st <= S_WAIT;
            else begin
`endif
            want = ((wb << lgn) >> LGE) + jb;
            which <= 2'd1;
            rq_valid <= 1'b1; rq_write <= 1'b0; rq_region <= 2'd1; rq_count <= 32'd1; rq_row <= want >> LGR;
            st <= S_REQ;
`ifdef TOY_DATA_DEP
            end
`endif
          end else begin                                        // both beats: E products
            s = acc;
            for (int m = 0; m < E; m++) s = s + $signed(wreg[16*m +: 16]) * $signed({1'b0, xreg[16*m +: 16]});
            acc <= s;
            if (jb + 32'd1 == nbeats) st <= S_OUT;
            else begin
              jb <= jb + 32'd1;
              want = ((wi << lgn) >> LGE) + jb + 32'd1;
              which <= 2'd0;
              rq_valid <= 1'b1; rq_write <= 1'b0; rq_region <= 2'd0; rq_count <= 32'd1; rq_row <= want >> LGR;
              st <= S_REQ;
            end
          end
        end
        S_OUT: begin                                            // the output stage, gemm's
          prod = acc * $signed({1'b0, mul});
          if (shift == 6'd0) rnd = prod;
          else rnd = (prod + (64'sd1 <<< (shift - 6'd1))) >>> shift;
          v = rnd + $signed({48'd0, zp});
          if (v < $signed({48'd0, lo})) y = lo;
          else if (v > $signed({48'd0, hi})) y = hi;
          else y = v[15:0];
`ifdef TOY_WRONG_RESULT
          if (wi == 32'd1) y = y ^ 16'd1;
`endif
          rowbuf[w] <= y;
          if (w + 32'd1 == 32'(RW)) begin
            st <= S_WREQ;
            rq_valid <= 1'b1; rq_write <= 1'b1; rq_region <= 2'd2; rq_count <= 32'd1;
`ifdef TOY_WRONG_ROW
            rq_row <= (row == 32'd0 && rrows > 32'd1) ? 32'd1 : row;
`else
            rq_row <= row;
`endif
          end else begin
            w <= w + 32'd1;
            st <= S_WORD;
          end
        end
        S_WREQ: if (rq_valid && rq_ready) begin
          rq_valid <= 1'b0;
          wd_valid <= 1'b1;
`ifdef TOY_REWRITE
          wd_data <= again ? row_beat(32'd0) : ~row_beat(32'd0);
`else
          wd_data <= row_beat(32'd0);
`endif
          k <= 32'd0;
          st <= S_WSEND;
        end
        S_WSEND: if (wd_valid && wd_ready) begin
`ifdef TOY_REWRITE
          if (k + 32'd1 == 32'(R) && !again) begin           // the first write is done: the same row again, right
            wd_valid <= 1'b0;
            again <= 1'b1;
            rq_valid <= 1'b1;
            st <= S_WREQ;
          end else
`endif
          if (k + 32'd1 == 32'(R)) begin
            again <= 1'b0;
            wd_valid <= 1'b0;
            w <= 32'd0;
            row <= row + 32'd1;
            st <= (row + 32'd1 == rrows) ? S_DONE : S_WORD;
          end else begin
            k <= k + 32'd1;
`ifdef TOY_REWRITE
            wd_data <= again ? row_beat(k + 32'd1) : ~row_beat(k + 32'd1);
`else
            wd_data <= row_beat(k + 32'd1);
`endif
          end
        end
        S_DONE: begin
          job_done <= 1'b1;
          st <= S_IDLE;
        end
        default: st <= S_IDLE;
      endcase
    end
  end
endmodule
