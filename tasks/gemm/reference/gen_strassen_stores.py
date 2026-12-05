#!/usr/bin/env python3
"""Port the maintainer Strassen references to gemm's stores interface."""
import argparse
import importlib.util
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
spec = importlib.util.spec_from_file_location("svgolf_strassen", os.path.join(HERE, "gen_strassen.py"))
legacy = importlib.util.module_from_spec(spec)
spec.loader.exec_module(legacy)

WRAPPER = r'''

// Adapter from the withdrawn streamed reference to the current activation/result stores.
module gemm #(parameter int LGE = 2, parameter int LAT = 3) (
  input logic clk, rst,
  input logic job_valid,
  input gemm_pkg::job_t job,
  output logic job_ready,
  output logic job_done,
  output logic rq_valid,
  output gemm_pkg::burst_t rq,
  input logic rq_ready,
  input logic rd_valid,
  input logic [16*(1<<LGE)-1:0] rd_data,
  output logic rd_ready,
  output logic x_rd,
  output gemm_pkg::seg_t x_addr,
  input logic [16*(1<<LGE)-1:0] x_data,
  output logic y_wr,
  output gemm_pkg::seg_t y_addr,
  output logic [16*(1<<LGE)-1:0] y_data
);
  logic legacy_job_ready, legacy_rq_valid, legacy_rd_ready, legacy_x_ready, legacy_y_valid;
  logic legacy_x_valid, legacy_y_ready;
  logic [31:0] legacy_rq_addr;
  logic [23:0] legacy_rq_len;
  logic [15:0] legacy_y_vec;
  logic [4:0] legacy_y_row;
  logic [16*(1<<LGE)-1:0] legacy_y_data;
  logic x_pending, active, prev_ready;
  logic [15:0] x_vec;
  logic [4:0] x_seg;
  logic [15:0] x_seg_last;
  logic [31:0] x_issued, x_total;

  gemm_legacy #(.LGE(LGE), .LAT(LAT)) u (
    .clk(clk), .rst(rst), .job_valid(job_valid), .job_lgn(job.lgn), .job_batch(job.batch), .job_mul(job.mul),
    .job_shift(job.shift), .job_zp(job.zp), .job_lo(job.lo), .job_hi(job.hi), .rq_ready(rq_ready),
    .rd_valid(rd_valid), .rd_data(rd_data), .x_valid(legacy_x_valid), .x_data(x_data), .y_ready(legacy_y_ready),
    .job_ready(legacy_job_ready), .rq_valid(legacy_rq_valid), .rq_addr(legacy_rq_addr), .rq_len(legacy_rq_len),
    .rd_ready(legacy_rd_ready), .x_ready(legacy_x_ready), .y_valid(legacy_y_valid), .y_vec(legacy_y_vec),
    .y_row(legacy_y_row), .y_data(legacy_y_data)
  );

  assign job_ready = legacy_job_ready;
  assign x_addr.vec = x_vec;
  assign x_addr.seg = x_seg;
  assign rq_valid = legacy_rq_valid;
  assign rq.addr = legacy_rq_addr;
  assign rq.len = legacy_rq_len;
  assign rd_ready = legacy_rd_ready;
  assign x_rd = !rst && legacy_x_ready && (x_issued < x_total);
  assign legacy_x_valid = x_pending;
  assign legacy_y_ready = 1'b1;
  assign y_wr = legacy_y_valid;
  assign y_addr.vec = legacy_y_vec;
  assign y_addr.seg = legacy_y_row;
  assign y_data = legacy_y_data;

  always_ff @(posedge clk) begin
    if (rst) begin
      x_pending <= 1'b0;
      active <= 1'b0;
      prev_ready <= 1'b0;
      job_done <= 1'b0;
      x_vec <= '0;
      x_seg <= '0;
      x_seg_last <= '0;
      x_issued <= '0;
      x_total <= '0;
    end else begin
      prev_ready <= legacy_job_ready;
      job_done <= active && legacy_job_ready && !prev_ready;
      if (job_valid && legacy_job_ready) begin
        active <= 1'b1;
        x_vec <= '0;
        x_seg <= '0;
        x_seg_last <= (16'(1) << (job.lgn - LGE)) - 1'b1;
        x_issued <= '0;
        x_total <= 32'(job.batch) * (32'(1) << (job.lgn - LGE));
      end else if (job_done) begin
        active <= 1'b0;
      end
      x_pending <= x_rd;
      if (x_rd) begin
        x_issued <= x_issued + 1'b1;
        if (x_seg == x_seg_last) begin
          x_seg <= '0;
          x_vec <= x_vec + 1'b1;
        end else x_seg <= x_seg + 1'b1;
      end
    end
  end
endmodule
'''


def text(name):
    old = legacy.design_text(name)
    old = old.replace("module gemm #(", "module gemm_legacy #(", 1)
    return old + WRAPPER


def declaration(name):
    old = legacy.declare(name)
    old["cycles"] = f"({old['cycles']})+2"
    return old


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("name", nargs="?", choices=("s1", "s2", "s2s"))
    ap.add_argument("out", nargs="?")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args(argv)
    names = (args.name,) if args.name else ("s1", "s2", "s2s")
    out = args.out or HERE
    if args.check:
        bad = []
        for name in names:
            sv, js = os.path.join(out, name + ".sv"), os.path.join(out, name + ".json")
            if not os.path.isfile(sv) or open(sv, encoding="utf-8").read() != text(name): bad.append(name + ".sv")
            if not os.path.isfile(js) or json.load(open(js, encoding="utf-8")) != declaration(name): bad.append(name + ".json")
        if bad:
            print("gen_strassen_stores.py --check: stale " + ", ".join(bad), file=sys.stderr)
            return 1
        print("gen_strassen_stores.py: ok")
        return 0
    if not args.write and args.name and not args.out:
        sys.stdout.write(text(args.name)); return 0
    os.makedirs(out, exist_ok=True)
    for name in names:
        with open(os.path.join(out, name + ".sv"), "w", encoding="utf-8") as fh: fh.write(text(name))
        with open(os.path.join(out, name + ".json"), "w", encoding="utf-8") as fh: json.dump(declaration(name), fh, indent=1); fh.write("\n")
    return 0

if __name__ == "__main__": raise SystemExit(main())
