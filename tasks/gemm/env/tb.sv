// The environment of task `gemm`: the external memory of the weights, the activation store, the result store and the
// job source, around one `gemm` design (or its scored netlist). It drives the stimulus files oracle.py wrote and
// records every transfer, read, write and done, and every change of the design's other control outputs, in a trace,
// which oracle.py judges (`check_trace`). Compile it after the task's package (gemm_pkg.sv: the port types).
//
//   +dir=DIR        the directory of the stimulus files and of the trace (trace.txt)
//   +njobs=K        jobs in jobs.hex (the run ends 64 cycles after the K-th job_done)
//   +nstall=K       words in stall.hex (read cyclically)
//   +maxcyc=K       give up after K cycles (`T` line)
//   +period=PS +tlat=PS +tbeat=PS   the clock's period and the memory's two times in ps (below)
// Compile with +define+GEMM_NETLIST around a gate netlist of the design (its parameters are fixed by the synthesis),
// and with -I naming this directory (memtime.svh). HOLD_BEATS: the most memory beats that may be due and not taken
// at once (below); 0: no bound (the count is still reported).
//
// Files (hex, one word per line): jobs.hex {x segments[32], x base[32], image beats[32], image base[32], hi, lo, zp,
// shift[8], mul, batch, lgn[8]}; mem.hex, the weights' images back to back, one beat per line; x.hex, the jobs'
// activations back to back, one segment per line (job j's segment k of vector b at x base + b * N/E + k);
// stall.hex, bit k pauses channel k (job_valid, rq_ready, rd_valid) in that cycle.
//
// THE WEIGHTS' MEMORY lives in TIME (+period, +tlat, +tbeat, integers in ps; memtime.svh): one burst at a time. A
// request is accepted only when no burst is outstanding; a request accepted at clock edge c (time c*period) has its
// beat k due at the first edge at or after c*period + tlat + k*tbeat at which the port is free for it (at most one
// beat per cycle) and the environment does not pause the memory (a paused cycle delays the memory's next beat: the
// memory is late, never the design). The memory buffers nothing (decided 2026-12-01): a beat is due whether or not the
// design takes it, and the count of beats due and not taken (the one offered included) is the HOLD measure; a design
// that takes every beat in the cycle it is offered holds 1. Beyond HOLD_BEATS the run names the error (an `E` line,
// once a job); no beat is ever dropped, and the trace's `H cyc n` line, before its end, gives the run's most. A burst
// reads the image of the job that was current when its request was accepted (the image changes in the cycle after a
// job is accepted). While rd_valid or job_valid is 0 the lines of that channel carry garbage. Without the three
// arguments: period 1, tlat LAT, tbeat 1 (LAT cycles, full rate).
//
// THE TWO STORES (decided 2026-12-02), timed in cycles and never paused. A job is IN PROGRESS from the cycle after it is
// accepted to the cycle of its job_done, both included; the environment offers the next job only after that job_done.
// The ACTIVATION STORE holds the job in progress's activations and nothing else: if x_rd is 1 in a cycle of the job,
// x_data in the next cycle is segment x_addr.seg of vector x_addr.vec; in every other cycle x_data is garbage, fresh
// every cycle. Nothing can be written to it. The RESULT STORE takes y_data as segment y_addr.seg of vector y_addr.vec
// at the edge that ends a cycle with y_wr = 1, and it has no read path at all: nothing in this file reads what the
// design wrote, so no input of the design can carry it. Every write goes to the trace (`W`), and oracle.py replays
// them in order, the last write of a segment holding, and judges the store at each job_done: every segment written
// in that job and holding the reference's value (a segment never written fails whatever the store held before). A
// read or a write outside the job in progress (a vector at or beyond its batch, a segment at or beyond N/E, or no job
// in progress) is refused, naming it (an `E` line); a read outside it returns garbage.
module gemm_tb #(
  parameter int LGE = 2,
  parameter int LAT = 3,
  parameter int MEMBEATS = 1 << 16,
  parameter int XSEGS = 1 << 16,
  parameter int MAXJOBS = 64,
  parameter int MAXSTALL = 1 << 14,
  parameter int HOLD_BEATS = 0
) (
  input logic clk
);
  localparam int E = 1 << LGE;
  localparam int MEMW = 16 * E;

`include "memtime.svh"

  logic             rst;
  logic             job_valid, job_ready, job_done;
  gemm_pkg::job_t   job;
  logic             rq_valid, rq_ready;
  gemm_pkg::burst_t rq;
  logic             rd_valid, rd_ready;
  logic [MEMW-1:0]  rd_data;
  logic             x_rd;
  gemm_pkg::seg_t   x_addr;
  logic [MEMW-1:0]  x_data;
  logic             y_wr;
  gemm_pkg::seg_t   y_addr;
  logic [MEMW-1:0]  y_data;

`ifdef GEMM_NETLIST
  gemm dut (.*);                                  // a netlist: synthesized at this point, no parameters left
`else
  gemm #(.LGE(LGE), .LAT(LAT)) dut (.*);
`endif

  logic [223:0]    jobs [0:MAXJOBS-1];
  logic [MEMW-1:0] mem [0:MEMBEATS-1];
  logic [MEMW-1:0] xs [0:XSEGS-1];
  logic [7:0]      stall [0:MAXSTALL-1];

  string  dir;
  integer fd, njobs, nstall, maxcyc;
  integer cyc, jnext, jcur, ndone, tail, done;
  bit     jact;                                  // a job is in progress (accepted, its job_done not yet seen)
  integer j_batch, j_nseg, j_xbase;              // the job in progress: its batch, N/E, its activations in x.hex
  bit     x_ok;                                  // this cycle's read is inside the job: its data comes next cycle
  integer x_at;
  integer b_act, b_req, b_k, b_left, b_ptr;      // the outstanding burst: its request's edge, beats taken, left
  longint b_total, b_prod;                       // its length and the beats the memory has made due so far
  longint held, h_max, h_cyc;                    // the hold measure: beats due and not taken, the run's most and when
  bit     h_said;                                // the bound's error said in this job
  longint period_ps, tlat_ps, tbeat_ps;          // the clock's period and the memory's two times
  integer img_base, img_size, img_base_n, img_size_n;
  logic [63:0] lfsr;
  logic [7:0]  st;
  logic [223:0] jw;
  // last cycle's view of the design's outputs (the hold rule and the change records)
  logic        p_first, p_jr, p_rqv, p_rdr, p_rqr;
  gemm_pkg::burst_t p_rq;
  // the environment's next values, driven with nonblocking assignments at the end of the block (no race with the design)
  logic        e_rst, e_jv, e_rqr, e_rdv;
  logic [MEMW-1:0] e_rdd, e_xd;
  gemm_pkg::job_t  e_job;

  function automatic logic [MEMW-1:0] garbage(input logic [63:0] s);
    logic [MEMW-1:0] g;
    for (int k = 0; k < MEMW; k += 16) g[k +: 16] = s[15:0] ^ 16'(k * 16'h9E37) ^ s[31:16];
    return g;
  endfunction

  initial begin
    if (!$value$plusargs("dir=%s", dir)) dir = ".";
    if (!$value$plusargs("njobs=%d", njobs)) njobs = 0;
    if (!$value$plusargs("nstall=%d", nstall)) nstall = 1;
    if (!$value$plusargs("maxcyc=%d", maxcyc)) maxcyc = 100000;
    if (!$value$plusargs("period=%d", period_ps)) period_ps = 1;
    if (!$value$plusargs("tlat=%d", tlat_ps)) tlat_ps = LAT;
    if (!$value$plusargs("tbeat=%d", tbeat_ps)) tbeat_ps = 1;
    $readmemh({dir, "/jobs.hex"}, jobs);
    $readmemh({dir, "/mem.hex"}, mem);
    $readmemh({dir, "/x.hex"}, xs);
    $readmemh({dir, "/stall.hex"}, stall);
    fd = $fopen({dir, "/trace.txt"}, "w");
    cyc = 0; jnext = 0; jcur = -1; ndone = 0; tail = 0; done = 0;
    jact = 1'b0; j_batch = 0; j_nseg = 0; j_xbase = 0; x_ok = 1'b0; x_at = 0;
    b_act = 0; b_req = 0; b_k = 0; b_left = 0; b_ptr = 0; b_total = 0; b_prod = 0;
    held = 0; h_max = 0; h_cyc = 0; h_said = 1'b0;
    img_base = 0; img_size = 0; img_base_n = 0; img_size_n = 0;
    lfsr = 64'h1234_5678_9ABC_DEF1;
    rst = 1'b1;
    job_valid = 1'b0; rq_ready = 1'b0; rd_valid = 1'b0;
    job = '0;
    rd_data = '0; x_data = '0;
    p_first = 1'b1;
  end

  always @(posedge clk) begin
    if (!done) begin
      e_rst = rst; e_jv = job_valid; e_rqr = rq_ready; e_rdv = rd_valid;
      e_rdd = rd_data;
      e_job = job;
      st = stall[cyc % nstall];
      lfsr = {lfsr[62:0], lfsr[63] ^ lfsr[62] ^ lfsr[60] ^ lfsr[59]};
      x_ok = 1'b0;
      if (!rst) begin
        // ---- what the design did in the cycle that ends at this edge
        if (!p_first) begin
          if (p_rqv && !p_rqr && !(rq_valid && rq == p_rq))
            $fwrite(fd, "E %0d the design dropped or changed a memory request before its transfer\n", cyc);
        end
        if (p_first || job_ready != p_jr || rq_valid != p_rqv || rd_ready != p_rdr || (rq_valid && rq != p_rq))
          $fwrite(fd, "S %0d %b%b%b %0d %0d\n", cyc, job_ready, rq_valid, rd_ready,
                  rq_valid ? rq.addr : 32'd0, rq_valid ? rq.len : 24'd0);
        p_first = 1'b0;
        p_jr = job_ready; p_rqv = rq_valid; p_rdr = rd_ready; p_rqr = rq_ready; p_rq = rq;

        // ---- the activation store: a read in this cycle, its data in the next
        if (x_rd) begin
          $fwrite(fd, "R %0d %0d %0d\n", cyc, x_addr.vec, x_addr.seg);
          if (!jact)
            $fwrite(fd, "E %0d the design read the activation store (vector %0d, segment %0d) with no job in progress\n",
                    cyc, x_addr.vec, x_addr.seg);
          else if (int'(x_addr.vec) >= j_batch || int'(x_addr.seg) >= j_nseg)
            $fwrite(fd, "E %0d the design read segment %0d of vector %0d, outside job %0d (%0d vectors of %0d segments)\n",
                    cyc, x_addr.seg, x_addr.vec, jcur, j_batch, j_nseg);
          else begin
            x_ok = 1'b1;
            x_at = j_xbase + int'(x_addr.vec) * j_nseg + int'(x_addr.seg);
          end
        end
        // ---- the result store: a write at this edge (no path reads it back)
        if (y_wr) begin
          $fwrite(fd, "W %0d %0d %0d %h\n", cyc, y_addr.vec, y_addr.seg, y_data);
          if (!jact)
            $fwrite(fd, "E %0d the design wrote the result store (vector %0d, segment %0d) with no job in progress%s\n",
                    cyc, y_addr.vec, y_addr.seg, jcur >= 0 ? " (after the job's job_done)" : "");
          else if (int'(y_addr.vec) >= j_batch || int'(y_addr.seg) >= j_nseg)
            $fwrite(fd, "E %0d the design wrote segment %0d of vector %0d, outside job %0d (%0d vectors of %0d segments)\n",
                    cyc, y_addr.seg, y_addr.vec, jcur, j_batch, j_nseg);
        end
        // ---- the job's end: the results are judged at this edge (oracle.py)
        if (job_done) begin
          if (!jact)
            $fwrite(fd, "E %0d job_done with no job in progress (a second job_done for one job, or one before any job)\n",
                    cyc);
          else begin
            $fwrite(fd, "C %0d %0d\n", cyc, jcur);
            jact = 1'b0;
            ndone = ndone + 1;
          end
        end

        // ---- transfers at this edge
        img_base = img_base_n; img_size = img_size_n;       // the image of the job accepted before this cycle
        if (job_valid && job_ready) begin
          $fwrite(fd, "J %0d %0d\n", cyc, jnext);
          jw = jobs[jnext];
          img_base_n = int'(jw[127:96]); img_size_n = int'(jw[159:128]);
          j_xbase = int'(jw[191:160]);
          j_batch = int'(jw[23:8]); j_nseg = 1 << (int'(jw[3:0]) - LGE);
          jcur = jnext; jnext = jnext + 1;
          jact = 1'b1;
          e_jv = 1'b0;
          h_said = 1'b0;
        end
        if (rq_valid && rq_ready) begin
          $fwrite(fd, "Q %0d %0d %0d\n", cyc, rq.addr, rq.len);
          if (rq.len == 0 || int'(rq.addr) + int'(rq.len) > img_size) begin
            $fwrite(fd, "E %0d the request (%0d beats at %0d) leaves the job's image\n", cyc, rq.len, rq.addr);
            b_left = 0;                                     // not served: the run times out
          end else begin
            b_act = 1; b_req = cyc; b_k = 0; b_left = int'(rq.len); b_ptr = img_base + int'(rq.addr);
            b_total = longint'(rq.len); b_prod = 0;
          end
        end
        if (rd_valid && rd_ready) begin
          $fwrite(fd, "D %0d\n", cyc);
          e_rdv = 1'b0;
          b_left = b_left - 1; b_ptr = b_ptr + 1; b_k = b_k + 1;
          if (b_left == 0) b_act = 0;
        end

        // ---- what the environment drives in the next cycle
        if (!e_jv && jnext < njobs && !jact && !st[0]) begin   // the next job only after the last one's job_done
          jw = jobs[jnext];
          e_jv = 1'b1;
          e_job.lgn = jw[3:0]; e_job.batch = jw[23:8]; e_job.mul = jw[39:24]; e_job.shift = jw[45:40];
          e_job.zp = jw[63:48]; e_job.lo = jw[79:64]; e_job.hi = jw[95:80];
        end
        if (!e_jv) begin                                    // no job offered: the job lines carry garbage
          e_job.lgn = lfsr[3:0]; e_job.batch = lfsr[19:4]; e_job.mul = lfsr[35:20]; e_job.shift = lfsr[41:36];
          e_job.zp = lfsr[57:42]; e_job.lo = lfsr[47:32]; e_job.hi = lfsr[63:48];
        end
        // the memory: beat b_prod becomes due at the next edge, cyc + 1, when (cyc + 1 - b_req) * period >= tlat +
        // b_prod * tbeat, unless the environment pauses the memory (one beat a cycle); the hold measure
        if (b_act != 0) begin
          b_prod = mt_ready(b_prod, b_total, st[2], longint'(cyc + 1 - b_req), period_ps, tlat_ps, tbeat_ps);
          held = b_prod - longint'(b_k);
          if (held < 0 || b_prod > b_total)
            $fwrite(fd, "E %0d testbench: a burst's counts are inconsistent\n", cyc);
          if (held > h_max) begin
            h_max = held; h_cyc = cyc;
          end
          if (HOLD_BEATS > 0 && held > HOLD_BEATS && !h_said) begin
            $fwrite(fd, "E %0d hold bound: the design left %0d memory beats due and not taken (the memory holds %0d: it buffers nothing)\n",
                    cyc, held, HOLD_BEATS);
            h_said = 1'b1;
          end
        end
        if (b_act != 0 && !e_rdv && !st[2] && longint'(b_k) < b_prod) begin
          e_rdv = 1'b1;
          e_rdd = mem[b_ptr];
        end
        if (!e_rdv) e_rdd = garbage(lfsr);
        e_rqr = (b_act == 0) && !st[1];

        if (ndone >= njobs && tail == 0) tail = cyc + 64;  // every job is done: watch 64 more cycles
        if (tail != 0 && cyc >= tail) begin
          $fwrite(fd, "H %0d %0d\n", h_cyc, h_max);
          $fwrite(fd, "F %0d\n", cyc);
          $fclose(fd);
          done = 1;
          $finish;
        end
      end
      // the activation store's output in the next cycle: the segment read in this one, else garbage
      e_xd = x_ok ? xs[x_at] : garbage({lfsr[31:0], lfsr[63:32]});
      if (cyc >= maxcyc && !done) begin
        $fwrite(fd, "H %0d %0d\n", h_cyc, h_max);
        $fwrite(fd, "T %0d\n", cyc);
        $fclose(fd);
        done = 1;
        $finish;
      end
      if (cyc == 2) e_rst = 1'b0;                            // reset held for the first three cycles
      rst <= e_rst; job_valid <= e_jv; rq_ready <= e_rqr; rd_valid <= e_rdv;
      rd_data <= e_rdd; x_data <= e_xd;
      job <= e_job;
      cyc = cyc + 1;
    end
  end
endmodule
