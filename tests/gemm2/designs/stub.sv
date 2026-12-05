// A scripted stub of `gemm2` for the environment's own tests (tests/gemm2/test_gemm2.py): it computes nothing. For each
// job it issues a fixed script of bursts and then job_done, always ready to take a read beat and offering each write
// beat as soon as its burst is accepted, so that under nominal timing every beat moves at the first edge the memory
// allows: the test measures each against the time rule.
//
//   1  write results row 0 with a pattern (word m of beat k: 16'h1000 + k*E + m, plus the job's count in the top byte)
//   2  read results row 0 (just written: the pattern comes back) into buffer A
//   3  read results row 1 (not written yet: arbitrary values) into buffer B
//   4  write results row 2 with buffer A, then results row 1 with buffer B (so the dump shows what the reads returned)
//   5  read weights rows 0 and 1 (one request, two rows), then every row of the activations (one request)
//   6  job_done
// The results region needs at least three rows. With +define+STUB_LATE_READ the stub takes no read beat during the
// first LATE cycles of the activations' burst (the hold measure's test); with +define+STUB_LATE_WRITE step 1 writes
// EVERY results row with the pattern and offers its first beat only LATE cycles after the request (the write side of
// the hold measure); with +define+STUB_WRITE_EARLY it raises wd_valid for the first write before its request is
// accepted (refused by the environment).
module gemm2 #(parameter int LGE = 2, parameter int LGR = 0, parameter int LAT = 3, parameter int LATE = 40) (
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

  logic [MEMW-1:0] bufa [0:R-1];
  logic [MEMW-1:0] bufb [0:R-1];
  logic [3:0]  step;          // 0 idle, 1..7 the script's bursts, 8 done
  logic        busy;          // the step's request accepted, its beats moving
  logic [31:0] k, total;      // beats moved, beats of the burst
  logic [31:0] arows;         // the activations' rows
  logic [31:0] late;          // cycles the late read still waits
  logic [7:0]  jobs_seen;
  logic        rq_write_n;
  logic [1:0]  rq_region_n;
  logic [31:0] rq_row_n, rq_count_n;

  function automatic logic [MEMW-1:0] pattern(input logic [31:0] beat, input logic [7:0] tag);
    logic [MEMW-1:0] v;
    for (int m = 0; m < E; m++) v[16*m +: 16] = {tag, 8'h00} ^ (16'h1000 + 16'(beat * E + m));
    return v;
  endfunction

  // the request of each step: write, region, row, count
  always_comb begin
    case (step)
`ifdef STUB_LATE_WRITE
      4'd1: {rq_write_n, rq_region_n, rq_row_n, rq_count_n} = {1'b1, 2'd2, 32'd0, arows};
`else
      4'd1: {rq_write_n, rq_region_n, rq_row_n, rq_count_n} = {1'b1, 2'd2, 32'd0, 32'd1};
`endif
      4'd2: {rq_write_n, rq_region_n, rq_row_n, rq_count_n} = {1'b0, 2'd2, 32'd0, 32'd1};
      4'd3: {rq_write_n, rq_region_n, rq_row_n, rq_count_n} = {1'b0, 2'd2, 32'd1, 32'd1};
      4'd4: {rq_write_n, rq_region_n, rq_row_n, rq_count_n} = {1'b1, 2'd2, 32'd2, 32'd1};
      4'd5: {rq_write_n, rq_region_n, rq_row_n, rq_count_n} = {1'b1, 2'd2, 32'd1, 32'd1};
      4'd6: {rq_write_n, rq_region_n, rq_row_n, rq_count_n} = {1'b0, 2'd0, 32'd0, 32'd2};
      4'd7: {rq_write_n, rq_region_n, rq_row_n, rq_count_n} = {1'b0, 2'd1, 32'd0, arows};
      default: {rq_write_n, rq_region_n, rq_row_n, rq_count_n} = '0;
    endcase
  end

  function automatic logic [MEMW-1:0] wbeat(input logic [3:0] s, input logic [31:0] b, input logic [7:0] tag);
    if (s == 4'd1) return pattern(b, tag);
    if (s == 4'd4) return bufa[b & 32'(R - 1)];
    return bufb[b & 32'(R - 1)];
  endfunction

  always_ff @(posedge clk) begin
    if (rst) begin
      job_ready <= 1'b0; job_done <= 1'b0; rq_valid <= 1'b0; rq_write <= 1'b0; rq_region <= 2'd0;
      rq_row <= 32'd0; rq_count <= 32'd0; rd_ready <= 1'b0; wd_valid <= 1'b0; wd_data <= '0;
      step <= 4'd0; busy <= 1'b0; k <= 32'd0; total <= 32'd0; arows <= 32'd0; late <= 32'd0; jobs_seen <= 8'd0;
    end else begin
      job_done <= 1'b0;
      if (step == 4'd0) begin
        job_ready <= 1'b1;
        rd_ready <= 1'b1;
        if (job_valid && job_ready) begin
          job_ready <= 1'b0;
          // the activations' rows: ceil(batch * N / E / 2^LGR)
          arows <= ((({16'd0, job_batch} << job_lgn) >> LGE) + R - 1) >> LGR;
          step <= 4'd1;
          busy <= 1'b0;
`ifdef STUB_WRITE_EARLY
          wd_valid <= 1'b1;
          wd_data <= pattern(32'd0, jobs_seen);
`endif
        end
      end else if (step == 4'd8) begin
        job_done <= 1'b1;
        jobs_seen <= jobs_seen + 8'd1;
        step <= 4'd0;
      end else if (!busy) begin
        if (!rq_valid) begin
          rq_valid <= 1'b1;
          {rq_write, rq_region, rq_row, rq_count} <= {rq_write_n, rq_region_n, rq_row_n, rq_count_n};
        end else if (rq_ready) begin
          rq_valid <= 1'b0;
          busy <= 1'b1;
          k <= 32'd0;
          total <= rq_count << LGR;
`ifdef STUB_LATE_WRITE
          late <= (step == 4'd1) ? 32'(LATE) : 32'd0;
`else
          late <= (step == 4'd7) ? 32'(LATE) : 32'd0;
`endif
`ifdef STUB_LATE_READ
          if (step == 4'd7) rd_ready <= 1'b0;
`endif
          if (rq_write) begin
`ifdef STUB_LATE_WRITE
            wd_valid <= step != 4'd1;
`else
            wd_valid <= 1'b1;
`endif
            wd_data <= wbeat(step, 32'd0, jobs_seen);
          end
        end
      end else begin
`ifdef STUB_LATE_READ
        if (late != 32'd0) begin
          late <= late - 32'd1;
          if (late == 32'd1) rd_ready <= 1'b1;
        end
`endif
`ifdef STUB_LATE_WRITE
        if (late != 32'd0) begin
          late <= late - 32'd1;
          if (late == 32'd1) wd_valid <= 1'b1;
        end
`endif
        if (rd_valid && rd_ready) begin
          if (step == 4'd2) bufa[k & 32'(R - 1)] <= rd_data;
          if (step == 4'd3) bufb[k & 32'(R - 1)] <= rd_data;
          k <= k + 32'd1;
          if (k + 32'd1 == total) begin
            busy <= 1'b0;
            step <= step + 4'd1;
          end
        end
        if (wd_valid && wd_ready) begin
          k <= k + 32'd1;
          if (k + 32'd1 == total) begin
            wd_valid <= 1'b0;
            busy <= 1'b0;
            step <= step + 4'd1;
          end else wd_data <= wbeat(step, k + 32'd1, jobs_seen);
        end
      end
    end
  end
endmodule
