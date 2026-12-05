// The environment of task `gemm2`: the external memory (three regions in rows behind one port shared by reads and
// writes, timed in picoseconds) and the job source, around one `gemm2` design (or its gate netlist). It drives the
// files oracle.py writes (`stimulus_files`) and records every transfer, every change of the design's control outputs
// and the results region at every job_done; oracle.py judges them (`check_trace`).
//
//   +dir=DIR          the directory of the stimulus files, the trace (trace.txt) and the results dumps (res<k>.hex)
//   +njobs=K          jobs in jobs.hex              +nstall=K   words in stall.hex (read cyclically)
//   +maxcyc=K         give up after K cycles (a `T` line)
//   +period=PS +tlat=PS +tbeat=PS   the clock's period and the memory's two times in ps (default: 1, LAT and 1)
//   +gseed=S          the seed of what unwritten result rows hold (oracle.py `garbage`: fresh in every run and job)
// Parameters: LGE, LGR, LAT (the design's); WBEATS, ABEATS, RBEATS (the depths of the weights', the activations' and
// the results' memories, in beats); MAXJOBS, MAXSTALL; HOLD_BEATS and HOLD_WBEATS (0: unbounded; else the most read
// beats due and not taken, and the most write slots due and not filled, before a named protocol error; nothing is
// ever dropped; decided 2026-12-03: both are task.json's `hold_beats`, 2, as gemm's: a read beat is taken and a
// write slot filled as it comes, the memory buffers nothing). Compile with +define+GEMM2_NETLIST around a gate netlist
// of the design, with -I naming gemm's environment directory (tasks/gemm/env: memtime.svh, the memory's time, which
// the two tasks share), after the task's package (gemm2_pkg.sv: the port types).
//
// Files (hex, one word a line): jobs.hex (oracle.py `job_word`: the job, its regions' first beats and rows), wmem.hex
// and amem.hex (every job's weights and activations, each padded to whole rows, back to back), stall.hex (bit k
// delays channel k in a cycle: the offer of a job, the acceptance of a request, the memory's next read beat, its next
// write slot).
//
// The memory (memtime.svh): one burst at a time; a request is accepted only when no burst is under way, and a request
// outside its region, a write outside the results region or a count of 0 is refused (an `E` line; no beat is served).
// Beat k of a burst requested at edge c is ready at the first edge at or after c*period + tlat + k*tbeat at which the
// port is free for it (one beat a cycle) and the environment does not delay it; a ready read beat waits for the design
// to take it, a ready write slot for the design to fill it (wd_ready stays 1 meanwhile unless the environment pauses
// it). The regions of a job are in effect from the cycle after its acceptance: its weights and activations, and the
// result rows holding arbitrary values (`garbage` of +gseed, the job and the beat) until written; a row counts as
// written when its last beat is. While a valid the environment drives is 0, its lines carry garbage.
//
// The trace (oracle.py `parse_trace`), one line an event, at the edge where it happens:
//   J cyc k | K cyc k | Q cyc w region row count | D cyc | B cyc | S cyc bits w region row count | H cyc k rd wr |
//   E cyc text | F cyc | T cyc
module gemm2_tb #(
  parameter int LGE = 2,
  parameter int LGR = 0,
  parameter int LAT = 3,
  parameter int WBEATS = 1 << 16,
  parameter int ABEATS = 1 << 16,
  parameter int RBEATS = 1 << 16,
  parameter int MAXJOBS = 64,
  parameter int MAXSTALL = 1 << 14,
  parameter int HOLD_BEATS = 0,
  parameter int HOLD_WBEATS = 0
) (
  input logic clk
);
  localparam int E = 1 << LGE;
  localparam int R = 1 << LGR;
  localparam int MEMW = 16 * E;
  localparam int RROWS = (RBEATS + R - 1) >> LGR;

`include "memtime.svh"

  logic             rst;
  logic             job_valid, job_ready, job_done;
  gemm2_pkg::job_t  job;
  logic             rq_valid, rq_ready;
  gemm2_pkg::rq_t   rq;
  logic             rd_valid, rd_ready;
  logic [MEMW-1:0]  rd_data;
  logic             wd_valid, wd_ready;
  logic [MEMW-1:0]  wd_data;

`ifdef GEMM2_NETLIST
  gemm2 dut (.*);                                 // a netlist: synthesized at its point, no parameters left
`else
  gemm2 #(.LGE(LGE), .LGR(LGR), .LAT(LAT)) dut (.*);
`endif

  logic [255:0]    jobs  [0:MAXJOBS-1];
  logic [MEMW-1:0] wmem  [0:WBEATS-1];
  logic [MEMW-1:0] amem  [0:ABEATS-1];
  logic [MEMW-1:0] rmem  [0:RBEATS-1];
  logic            rwr   [0:RROWS-1];
  logic [7:0]      stall [0:MAXSTALL-1];

  string  dir;
  integer fd, fdr, njobs, nstall, maxcyc;
  integer cyc, jnext, jcur, tail, done, last_k;
  bit     jbusy;                                   // a job accepted, its job_done not seen yet
  longint period_ps, tlat_ps, tbeat_ps, gseed;
  // the regions in effect (the job accepted before this cycle) and those of the job accepted at this edge
  longint wb, wrows, ab, arows, rrows, wb_n, wrows_n, ab_n, arows_n, rrows_n;
  integer gjob, gjob_n;
  // the burst under way: direction, region, request edge, first beat in its region, beats, ready, taken
  bit     b_act, b_w;
  integer b_region;
  longint b_req, b_first, b_total, b_prod, b_taken;
  // the hold measure: the most beats ready and not taken (reads) / not filled (writes), in the job and in the run
  longint held, h_rd, h_wr, h_rd_run, h_wr_run, lim, t;
  bit     h_rd_said, h_wr_said, wd_said, dly;
  logic [63:0] lfsr;
  logic [7:0]  st;
  logic [255:0] jw;
  // last cycle's view of the design's outputs and of the environment's readies (the hold rule, the change records)
  logic        p_first, p_jr, p_rqv, p_rdr, p_wdv, p_jd, p_rqr, p_wdr;
  gemm2_pkg::rq_t p_rq;
  logic [MEMW-1:0] p_wdd;
  // the environment's next values, driven with nonblocking assignments at the end of the block
  logic        e_rst, e_jv, e_rqr, e_rdv, e_wdr;
  logic [MEMW-1:0] e_rdd;
  gemm2_pkg::job_t e_job;

  // what an unwritten result beat holds: oracle.py `garbage(seed, job, beat, LGE)`
  function automatic logic [MEMW-1:0] unwritten(input longint seed, input integer job, input longint beat);
    logic [MEMW-1:0] g;
    logic [63:0] base;
    base = mt_mix(mt_mix(64'(seed)) + 64'(job) * 64'hD1B5_4A32_D192_ED03);
    for (int m = 0; m < MEMW / 64; m++)
      g[64*m +: 64] = mt_mix(base + 64'(beat) * 64'h9E37_79B9_7F4A_7C15 + 64'(m) * 64'hBF58_476D_1CE4_E5B9);
    return g;
  endfunction

  // the lines of a channel whose valid is 0
  function automatic logic [MEMW-1:0] noise(input logic [63:0] s);
    logic [MEMW-1:0] g;
    for (int k = 0; k < MEMW; k += 16) g[k +: 16] = s[15:0] ^ 16'(k * 16'h9E37) ^ s[31:16];
    return g;
  endfunction

  // beat `t` of a region of the job in effect (`job`: its index, for the arbitrary contents)
  function automatic logic [MEMW-1:0] region_beat(input integer region, input longint t, input integer job);
    if (region == 0) return wmem[wb + t];
    if (region == 1) return amem[ab + t];
    if (rwr[t >> LGR]) return rmem[t];
    return unwritten(gseed, job, t);
  endfunction

  initial begin
    if (!$value$plusargs("dir=%s", dir)) dir = ".";
    if (!$value$plusargs("njobs=%d", njobs)) njobs = 0;
    if (!$value$plusargs("nstall=%d", nstall)) nstall = 1;
    if (!$value$plusargs("maxcyc=%d", maxcyc)) maxcyc = 100000;
    if (!$value$plusargs("period=%d", period_ps)) period_ps = 1;
    if (!$value$plusargs("tlat=%d", tlat_ps)) tlat_ps = LAT;
    if (!$value$plusargs("tbeat=%d", tbeat_ps)) tbeat_ps = 1;
    if (!$value$plusargs("gseed=%d", gseed)) gseed = 1;
    $readmemh({dir, "/jobs.hex"}, jobs);
    $readmemh({dir, "/wmem.hex"}, wmem);
    $readmemh({dir, "/amem.hex"}, amem);
    $readmemh({dir, "/stall.hex"}, stall);
    fd = $fopen({dir, "/trace.txt"}, "w");
    cyc = 0; jnext = 0; jcur = -1; tail = 0; done = 0; last_k = -2; jbusy = 1'b0;
    wb = 0; wrows = 0; ab = 0; arows = 0; rrows = 0; gjob = -1;
    wb_n = 0; wrows_n = 0; ab_n = 0; arows_n = 0; rrows_n = 0; gjob_n = -1;
    b_act = 1'b0; b_w = 1'b0; b_region = 0; b_req = 0; b_first = 0; b_total = 0; b_prod = 0; b_taken = 0;
    h_rd = 0; h_wr = 0; h_rd_run = 0; h_wr_run = 0; h_rd_said = 1'b0; h_wr_said = 1'b0; wd_said = 1'b0;
    for (int x = 0; x < RROWS; x++) rwr[x] = 1'b0;
    lfsr = 64'h1234_5678_9ABC_DEF1;
    rst = 1'b1;
    job_valid = 1'b0; rq_ready = 1'b0; rd_valid = 1'b0; wd_ready = 1'b0;
    job = '0;
    rd_data = '0;
    p_first = 1'b1;
  end

  always @(posedge clk) begin
    if (done == 0) begin
      e_rst = rst; e_jv = job_valid; e_rqr = rq_ready; e_rdv = rd_valid; e_wdr = wd_ready; e_rdd = rd_data;
      e_job = job;
      st = stall[cyc % nstall];
      lfsr = {lfsr[62:0], lfsr[63] ^ lfsr[62] ^ lfsr[60] ^ lfsr[59]};
      if (!rst) begin
        // ---- the design's side of the cycle that ends at this edge
        if (!p_first) begin
          if (p_rqv && !p_rqr && !(rq_valid && rq == p_rq))
            $fwrite(fd, "E %0d the design dropped or changed a memory request before its transfer\n", cyc);
          if (p_wdv && !p_wdr && !(wd_valid && wd_data == p_wdd))
            $fwrite(fd, "E %0d the design dropped or changed a write beat before its transfer\n", cyc);
        end
        if (wd_valid && !(b_act && b_w && b_taken < b_total)) begin
          if (!wd_said)
            $fwrite(fd, "E %0d the design offered a write beat (wd_valid) while no write burst is under way\n", cyc);
          wd_said = 1'b1;
        end else wd_said = 1'b0;
        if (p_first || job_ready != p_jr || rq_valid != p_rqv || rd_ready != p_rdr || wd_valid != p_wdv
            || job_done != p_jd || (rq_valid && rq != p_rq))
          $fwrite(fd, "S %0d %b%b%b%b%b %0d %0d %0d %0d\n", cyc, job_ready, rq_valid, rd_ready, wd_valid, job_done,
                  rq_valid ? rq.write : 1'b0, rq_valid ? rq.region : 2'd0, rq_valid ? rq.row : 32'd0,
                  rq_valid ? rq.count : 32'd0);
        p_first = 1'b0;
        p_jr = job_ready; p_rqv = rq_valid; p_rdr = rd_ready; p_wdv = wd_valid; p_jd = job_done;
        p_rq = rq; p_wdd = wd_data;
        p_rqr = rq_ready; p_wdr = wd_ready;

        // ---- transfers at this edge
        wb = wb_n; wrows = wrows_n; ab = ab_n; arows = arows_n; rrows = rrows_n; gjob = gjob_n;
        if (job_valid && job_ready) begin
          $fwrite(fd, "J %0d %0d\n", cyc, jnext);
          jw = jobs[jnext];
          wb_n = longint'(jw[127:96]); wrows_n = longint'(jw[159:128]); ab_n = longint'(jw[191:160]);
          arows_n = longint'(jw[223:192]); rrows_n = longint'(jw[255:224]); gjob_n = jnext;
          for (longint x = 0; x < rrows_n && x < RROWS; x++) rwr[x] = 1'b0;
          if (rrows_n > RROWS)
            $fwrite(fd, "E %0d testbench: job %0d's results region (%0d rows) is deeper than RBEATS\n", cyc, jnext,
                    rrows_n);
          jcur = jnext; jnext = jnext + 1; jbusy = 1'b1;
          h_rd = 0; h_wr = 0; h_rd_said = 1'b0; h_wr_said = 1'b0;
          e_jv = 1'b0;
        end
        if (rq_valid && rq_ready) begin
          $fwrite(fd, "Q %0d %0d %0d %0d %0d\n", cyc, rq.write, rq.region, rq.row, rq.count);
          lim = rq.region == 2'd0 ? wrows : rq.region == 2'd1 ? arows : rq.region == 2'd2 ? rrows : 0;
          if (rq.region == 2'd3)
            $fwrite(fd, "E %0d a request names region 3 (the regions are 0, 1 and 2): refused\n", cyc);
          else if (rq.write && rq.region != 2'd2)
            $fwrite(fd, "E %0d a write to region %0d, which is read only: refused\n", cyc, rq.region);
          else if (rq.count == 0 || longint'(rq.row) + longint'(rq.count) > lim)
            $fwrite(fd, "E %0d a request of %0d rows from row %0d leaves region %0d (%0d rows): refused\n", cyc,
                    rq.count, rq.row, rq.region, lim);
          else begin
            b_act = 1'b1; b_w = rq.write; b_region = int'(rq.region); b_req = cyc;
            b_first = longint'(rq.row) << LGR; b_total = longint'(rq.count) << LGR; b_prod = 0; b_taken = 0;
          end
        end
        if (rd_valid && rd_ready) begin
          $fwrite(fd, "D %0d\n", cyc);
          e_rdv = 1'b0;
          if (!(b_act && !b_w && b_taken < b_prod))
            $fwrite(fd, "E %0d testbench: a read beat outside a read burst\n", cyc);
          b_taken = b_taken + 1;
        end
        if (wd_valid && wd_ready) begin
          $fwrite(fd, "B %0d\n", cyc);
          if (!(b_act && b_w && b_taken < b_prod))
            $fwrite(fd, "E %0d testbench: a write beat outside a write burst\n", cyc);
          else begin
            t = b_first + b_taken;
            rmem[t] = wd_data;
            if ((t & longint'(R - 1)) == longint'(R - 1)) rwr[t >> LGR] = 1'b1;
          end
          b_taken = b_taken + 1;
        end
        if (b_act && b_taken >= b_total) b_act = 1'b0;
        if (job_done) begin
          $fwrite(fd, "K %0d %0d\n", cyc, jcur);
          if (jbusy && cyc != last_k + 1) begin
            fdr = $fopen($sformatf("%s/res%0d.hex", dir, jcur), "w");
            for (longint x = 0; x < (rrows_n << LGR) && x < RBEATS; x++)
              $fwrite(fdr, "%h\n", region_beat(2, x, gjob_n));
            $fclose(fdr);
            $fwrite(fd, "H %0d %0d %0d %0d\n", cyc, jcur, h_rd, h_wr);
            jbusy = 1'b0;
          end
          last_k = cyc;
        end

        // ---- the memory: the burst's next beat (a read) or slot (a write) for the next edge, and the hold measure
        if (b_act) begin
          dly = b_w ? st[3] : st[2];
`ifdef GEMM2_TB_FAULT_EARLY
          b_prod = mt_ready(b_prod, b_total, dly, longint'(cyc + 2) - b_req, period_ps, tlat_ps, tbeat_ps);
`else
          b_prod = mt_ready(b_prod, b_total, dly, longint'(cyc + 1) - b_req, period_ps, tlat_ps, tbeat_ps);
`endif
          held = b_prod - b_taken;
          if (held < 0 || b_prod > b_total)
            $fwrite(fd, "E %0d testbench: a burst's counts are inconsistent\n", cyc);
          if (!b_w) begin
            if (held > h_rd) h_rd = held;
            if (HOLD_BEATS > 0 && held > HOLD_BEATS && !h_rd_said) begin
              $fwrite(fd, "E %0d hold bound: the design left %0d read beats due and not taken (the memory holds %0d: it buffers nothing)\n",
                      cyc, held, HOLD_BEATS);
              h_rd_said = 1'b1;
            end
          end else begin
            if (held > h_wr) h_wr = held;
            if (HOLD_WBEATS > 0 && held > HOLD_WBEATS && !h_wr_said) begin
              $fwrite(fd, "E %0d hold bound: the design left %0d write slots due and not filled (the memory waits for %0d: it buffers nothing)\n",
                      cyc, held, HOLD_WBEATS);
              h_wr_said = 1'b1;
            end
          end
          if (h_rd > h_rd_run) h_rd_run = h_rd;
          if (h_wr > h_wr_run) h_wr_run = h_wr;
        end
        if (!e_rdv && b_act && !b_w && b_taken < b_prod && !st[2]) begin
          e_rdv = 1'b1;
          e_rdd = region_beat(b_region, b_first + b_taken, gjob);
        end
        if (!e_rdv) e_rdd = noise(lfsr);
        e_wdr = b_act && b_w && b_taken < b_prod && !st[3];
        e_rqr = !b_act && !st[1];

        // ---- the job source: the next job only after the previous one's job_done
        if (!e_jv && !jbusy && jnext < njobs && !st[0]) begin
          jw = jobs[jnext];
          e_jv = 1'b1;
          e_job.lgn = jw[3:0]; e_job.batch = jw[23:8]; e_job.mul = jw[39:24]; e_job.shift = jw[45:40];
          e_job.zp = jw[63:48]; e_job.lo = jw[79:64]; e_job.hi = jw[95:80];
        end
        if (!e_jv) begin                                    // no job offered: the job lines carry garbage
          e_job.lgn = lfsr[3:0]; e_job.batch = lfsr[19:4]; e_job.mul = lfsr[35:20]; e_job.shift = lfsr[41:36];
          e_job.zp = lfsr[57:42]; e_job.lo = lfsr[47:32]; e_job.hi = lfsr[63:48];
        end

        if (jnext >= njobs && !jbusy && tail == 0) tail = cyc + 64;   // every job done: watch 64 more cycles
        if (tail != 0 && cyc >= tail) begin
          $fwrite(fd, "H %0d -1 %0d %0d\n", cyc, h_rd_run, h_wr_run);
          $fwrite(fd, "F %0d\n", cyc);
          $fclose(fd);
          done = 1;
          $finish;
        end
      end
      if (cyc >= maxcyc && done == 0) begin
        $fwrite(fd, "H %0d -1 %0d %0d\n", cyc, h_rd_run, h_wr_run);
        $fwrite(fd, "T %0d\n", cyc);
        $fclose(fd);
        done = 1;
        $finish;
      end
      if (cyc == 2) e_rst = 1'b0;                             // reset held for the first three cycles
      rst <= e_rst; job_valid <= e_jv; rq_ready <= e_rqr; rd_valid <= e_rdv; rd_data <= e_rdd; wd_ready <= e_wdr;
      job <= e_job;
      cyc = cyc + 1;
    end
  end
endmodule
