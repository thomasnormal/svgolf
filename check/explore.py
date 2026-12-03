#!/usr/bin/env python3.12
"""svGolf exploration check: an UNPROVED design of a stream task against the task's oracle, by simulation.

For a task of kind `explore-stream` (tasks/gemm) there is no trusted statement yet, so nothing here is a proof.
What the stage does, for each point of task.json `explore.points` (a point is the top module's parameters):

  memory       the external memory is timed in picoseconds (decided 2026-11-30): a request accepted at clock edge c
               has its beat k valid at the first edge at or after c*period + tlat + k*tbeat, at most one beat per
               cycle (the environment's run-time arguments +period, +tlat, +tbeat). A small point runs under the
               task's notional timings (`explore.timings`); the point marked `"memory": "scored"` is the scored
               parameters at the clock period given (the effective period, check.py), LAT = ceil(tlat / period),
               its random sources keyed on LGE alone so that every entry sees the same jobs there. The memory
               buffers nothing (decided 2026-12-01): a beat falls due at its time whether the design is ready or
               not; every run counts the beats due and not taken (the one on offer included, on the memory's own
               schedule: the environment's pauses and a clock slower than the beat never add to it), records the
               most per run (`held`) and per point (`held_max`), and is refused past `explore.hold_beats`.
  build       Verilator compiles the design with the task's package (task.json `package`: the port types, compiled
               first) and environment (tasks/<t>/env/tb.sv: the weights' memory, the activation store, the result
               store) and the behavioural models of the SRAM catalogue; every register and memory word starts at a
               random value (`--x-initial unique`, a seed per run).
  results      per seed, a job list from the oracle with random pauses on the job channel and the weights' memory
               (the two stores are never paused, decided 2026-12-02), under one of the point's memory timings in
               turn: at every job_done the result store, replayed from the design's writes (the last write of a
               segment holding), has every segment of the job written in the job with the reference's data; every
               read and write inside the job in progress, every request inside the job's image, no request dropped
               before its transfer, no read and write of one SRAM block in a cycle, every memory beat no earlier than
               its time (oracle `check_trace`). A job list may be the oracle's `sweep`: one job per shift 0..63 of
               the output stage.
  independence the same run again on OTHER weights and activations, of another KIND for every job (the same jobs'
               sizes and layer parameters, the same pauses, the same power-up seed): the request stream, the reads,
               the writes' places, every valid, ready and done the design drives must be equal cycle for cycle
               (oracle `control_trace`).
  cycles       identical jobs back to back at nominal timing (no pause, every beat at its earliest time), at every
               memory timing of the point: the cycles between consecutive jobs' job_done must be steady and equal the
               entry's declared formula (`cycles`), which the score evaluates at the scored job.
  drawn jobs   a few jobs drawn at random at every point from the run's salted source (`draws`: the scale, the batch
               within a work bound, one of the point's timings), each run twice with identity weights: the formula
               must give their cycles too. A formula describes the design at every legal job, not only at the
               checked shapes.
  scored job   at the point marked `scored_job` (the scored parameters): the SCORED JOB itself, twice back to back
               at nominal timing, with identity weights (the reference's sums are then the activations, so the
               job of 4096 x 4096 x 4096 can be judged): every result right, and the cycles from the first job's
               job_done to the second's equal to the declared formula at the scored job. The score's cycle count is
               therefore a measured one, for these weights; so is the weights' traffic shown beside it (the beats
               the second job read, `weight_beats`).
A point may name its own job lists (`shapes`, `cycle_shapes`): the point at the SCORED parameters runs the design
text as it is scored (16,384 cells in the plain array) on short jobs up to the largest layer, and the scored job.
  netlist      at the points marked `netlist`, the same `results` runs on the gate netlist the pinned passes
               write with the hierarchy kept, as for the score (SRAM blocks as their models): the scored cells'
               flow, not the source.
  at once      the runs of one point are independent of each other (each a function of its own seeded inputs and
               the point's one model), so they run two at a time (SVGOLF_EXPLORE_JOBS; the two CPUs a check is
               given), the largest first (the scored job) and then in the order above, and are judged in that order:
               the first failure and the record reported with it are those of the runs one at a time, and the runs
               the check would not have reached are stopped (`Runs`, 2026-12-03). Each point's record says where
               its time went (`timing`: the build's two steps, every run's seconds, cycles and model seconds), and
               stderr says it too, with the model's speed and what it makes of the scored job's time.

The declaration (`--declare FILE`, JSON): {"cycles": "<formula>", "layout": null | {...}, "period_ps": P,
"abc_script": "<ABC commands>"}; the layout is the oracle's (`check_layout`); `period_ps` is optional (a design may
declare a clock slower than its composed period, never faster: check.py takes the larger); `abc_script` is optional
(absent or null: the pinned ABC script; else the entry's own, score/abc_script.py, checked here before anything
runs; the synthesis of check.py and score/hier.py uses it, the simulations here do not depend on it). A formula uses the names n, batch, e, lat, period, tlat, tbeat
(period, tlat, tbeat in ps; lat = ceil(tlat / period)), integers, + - * // %, parentheses, and min(...), max(...),
ceil_div(a, b); at most 4,000 characters.

    python3.12 check/explore.py tasks/gemm design.sv --declare design.json [--work DIR] [--no-scored-job]
        [--period-ps P]

Exit status 0: every check passed; 1: a check failed; 3: infrastructure. The result JSON goes to stdout.
"""
import argparse
import ast
import hashlib
import importlib.util
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from concurrent import futures

HERE = os.path.dirname(os.path.abspath(__file__))
SVGOLF = os.path.dirname(HERE)
for _p in (HERE, os.path.join(SVGOLF, "score")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import abc_script  # noqa: E402
import postsynth  # noqa: E402
import sandbox  # noqa: E402

KIND = "explore-stream"
SRAM_TABLE = os.path.join(SVGOLF, "score", "sram_asap7.json")
TB_TOP = "gemm_tb"
SALT_ENV = "SVGOLF_POSTSYNTH_SALT"

MAIN_CPP = r"""
#include "VEXP.h"
#include "verilated.h"
int main(int argc, char** argv) {
  VerilatedContext* ctx = new VerilatedContext;
  ctx->commandArgs(argc, argv);
  VEXP* top = new VEXP{ctx};
  top->clk = 0;
  while (!ctx->gotFinish()) {
    top->clk = !top->clk;
    top->eval();
    ctx->timeInc(1);
  }
  top->final();
  delete top;
  delete ctx;
  return 0;
}
"""


class Reject(Exception):
    def __init__(self, msg, record=None):
        super().__init__(msg)
        self.msg, self.record = msg, record


class InfraError(Exception):
    pass


# ---------------------------------------------------------------------------------------- the SRAM catalogue
def sram_table(path=SRAM_TABLE):
    with open(path) as fh:
        return json.load(fh)


def sram_names(table=None):
    return [b["name"] for b in (table or sram_table())["blocks"]]


def sram_models(kind="sim", table=None):
    """The catalogue blocks as SystemVerilog modules. `sim`: the behavioural model (one port; a write stores,
    else a read latches the word on dataout; a read and a write in one cycle print a rule violation). `blackbox`:
    the ports only, for the synthesis runs, where a block stays an instance."""
    out = ["// The open ASAP7 SRAM catalogue (score/sram_asap7.json), "
           + ("behavioural models for simulation." if kind == "sim" else "ports only: a block stays an instance.")
           + "\n// Generated (check/explore.py `sram_models`); do not edit.\n"]
    for b in (table or sram_table())["blocks"]:
        ports = (f"  input  logic clk,\n  input  logic [{b['addr_bits'] - 1}:0] ADDRESS,\n"
                 f"  input  logic [{b['width'] - 1}:0] wd,\n  input  logic banksel, read, write,\n"
                 f"  output logic [{b['width'] - 1}:0] dataout\n")
        if kind == "blackbox":
            out.append(f"(* blackbox *)\nmodule {b['name']} (\n{ports});\nendmodule\n")
            continue
        out.append(
            f"module {b['name']} (\n{ports});\n"
            f"  logic [{b['width'] - 1}:0] mem [0:{b['words'] - 1}];\n"
            "  always @(posedge clk)\n"
            "    if (banksel) begin\n"
            "      if (read & write) $display(\"SRAM-RULE read and write in one cycle: %m\");\n"
            "      if (write) mem[ADDRESS] <= wd;\n"
            "      else if (read) dataout <= mem[ADDRESS];\n"
            "    end\n"
            "endmodule\n")
    return "\n".join(out)


# ------------------------------------------------------------------------------------------- the declaration
ALLOWED_NAMES = ("n", "batch", "e", "lat", "period", "tlat", "tbeat")


def _formula_fn(text):
    """The cycle formula as a function of (n, batch, e, lat, period, tlat, tbeat). Raises ValueError on anything outside
    the grammar."""
    if not isinstance(text, str) or len(text) > 4000:
        raise ValueError("the cycle formula is a string of at most 4000 characters")
    try:
        tree = ast.parse(text, mode="eval")
    except (RecursionError, MemoryError):
        raise ValueError("the cycle formula nests too deeply")

    def ev(node, env):
        if isinstance(node, ast.Expression):
            return ev(node.body, env)
        if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
            return node.value
        if isinstance(node, ast.Name) and node.id in ALLOWED_NAMES:
            return env[node.id]
        if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod)):
            a, b = ev(node.left, env), ev(node.right, env)
            if isinstance(node.op, ast.Add):
                return a + b
            if isinstance(node.op, ast.Sub):
                return a - b
            if isinstance(node.op, ast.Mult):
                return a * b
            if b == 0:
                raise ValueError("division by zero in the cycle formula")
            return a // b if isinstance(node.op, ast.FloorDiv) else a % b
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -ev(node.operand, env)
        if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and not node.keywords
                and node.func.id in ("min", "max", "ceil_div")):
            args = [ev(a, env) for a in node.args]
            if node.func.id == "ceil_div":
                if len(args) != 2 or args[1] == 0:
                    raise ValueError("ceil_div(a, b) takes two arguments, b nonzero")
                return -(-args[0] // args[1])
            if len(args) < 2:
                raise ValueError(f"{node.func.id}(...) takes at least two arguments")
            return (min if node.func.id == "min" else max)(args)
        raise ValueError("the cycle formula uses the names n, batch, e, lat, period, tlat, tbeat, integers, + - * // %, "
                         "parentheses, "
                         "min(...), max(...) and ceil_div(a, b); not `" + ast.unparse(node)[:60] + "`")
    try:
        ev(tree, dict.fromkeys(ALLOWED_NAMES, 8))   # every node is checked once, before any use
    except RecursionError:
        raise ValueError("the cycle formula nests too deeply (write long sums with fewer levels, e.g. in max(...))")
    return lambda n, batch, e, lat, period=1, tlat=None, tbeat=1: ev(
        tree, {"n": n, "batch": batch, "e": e, "lat": lat, "period": period, "tlat": lat * period if tlat is None else tlat,
               "tbeat": tbeat})


def load_declare(path, oracle):
    """The entry's declaration: (dict, None) or (None, why). Its `abc_script` (optional; absent or null: the pinned
    script) is checked here, before anything runs, and kept in its canonical form (score/abc_script.py)."""
    if path is None:
        return {"cycles": None, "layout": None, "abc_script": None}, None
    try:
        with open(path) as fh:
            d = json.load(fh)
    except (OSError, ValueError) as e:
        return None, f"cannot read the declaration {os.path.basename(path)}: {e}"
    if not isinstance(d, dict) or set(d) - {"cycles", "layout", "note", "period_ps", "abc_script"}:
        return None, "the declaration is an object with the keys cycles, layout, period_ps, abc_script (and note)"
    script, why = abc_script.check(d.get("abc_script"))
    if why:
        return None, f"the declared ABC script (abc_script): {why}"
    if d.get("period_ps") is not None and not (isinstance(d["period_ps"], int) and not isinstance(d["period_ps"], bool)
                                               and 1 <= d["period_ps"] <= 1000000):
        return None, "the declared period (period_ps) is an integer number of ps, 1 to 1,000,000"
    if d.get("layout") is not None:
        why = oracle.check_layout(d["layout"])
        if why:
            return None, f"the declared layout: {why}"
    if d.get("cycles") is not None:
        try:
            _formula_fn(d["cycles"])
        except (ValueError, SyntaxError) as e:
            return None, f"the declared cycle formula: {e}"
    return {"cycles": d.get("cycles"), "layout": d.get("layout"), "period_ps": d.get("period_ps"),
            "abc_script": script}, None


def width_at(expr, params):
    """A port width of task.json at `params`: integers, the parameters' names, + - * //, parentheses and 2**x."""
    def ev(n):
        if isinstance(n, ast.Expression):
            return ev(n.body)
        if isinstance(n, ast.Constant) and isinstance(n.value, int) and not isinstance(n.value, bool):
            return n.value
        if isinstance(n, ast.Name) and n.id in params:
            return int(params[n.id])
        if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv)):
            a, b = ev(n.left), ev(n.right)
            return a + b if isinstance(n.op, ast.Add) else a - b if isinstance(n.op, ast.Sub) else \
                a * b if isinstance(n.op, ast.Mult) else a // b
        if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Pow) and ev(n.left) == 2 and 0 <= ev(n.right) <= 24:
            return 1 << ev(n.right)
        raise InfraError(f"task.json `ports`: the width {expr!r} is not an expression of the parameters")
    return ev(ast.parse(str(expr), mode="eval"))


def memory_lat(memory):
    """lat, the first beat's latency in whole cycles: ceil(tlat / period)."""
    return -(-memory["tlat"] // memory["period"])


def cycles_at(declare, point, lgn, batch, memory=None):
    mem = memory or {"period": 1, "tlat": point["LAT"], "tbeat": 1}
    return _formula_fn(declare["cycles"])(1 << lgn, batch, 1 << point["LGE"], memory_lat(mem), mem["period"],
                                          mem["tlat"], mem["tbeat"])


# ---------------------------------------------------------------------------------------------- the stimulus
def _hex(v, bits):
    return f"{v:0{(bits + 3) // 4}x}"


def write_stimulus(d, point, job_list, layout, stall_words, oracle, depth=None):
    """The files env/tb.sv reads, in directory `d`. Returns (images, result segments, memory beats, activation
    segments). Consecutive jobs on the SAME weights (one object) share one image in the memory file, and on the SAME
    activations one image in the activation file. `depth`: the environment's (memory beats, activation segments) at
    this point; a job list that needs more is the task's fault (task.json `mem_beats`, `x_segs`), said in words
    instead of a simulator abort."""
    lge = point["LGE"]
    memw = 16 << lge
    images, bases, stored, base = [], [], [], 0
    for k, j in enumerate(job_list):
        if k and j["W"] is job_list[k - 1]["W"] and j["lgn"] == job_list[k - 1]["lgn"]:
            images.append(images[-1])
            bases.append(bases[-1])
            continue
        images.append(oracle.image(j["W"], j["lgn"], lge, layout))
        bases.append(base)
        stored.append(images[-1])
        base += len(images[-1])
    xs, xbases, xstored, nx = [], [], [], 0
    for k, j in enumerate(job_list):
        if k and j["X"] is job_list[k - 1]["X"] and j["lgn"] == job_list[k - 1]["lgn"]:
            xs.append(xs[-1])
            xbases.append(xbases[-1])
            continue
        xs.append(oracle.x_image(j, lge))
        xbases.append(nx)
        xstored.append(xs[-1])
        nx += len(xs[-1])
    os.makedirs(d, exist_ok=True)
    with open(os.path.join(d, "jobs.hex"), "w") as fh:
        for j, img, x, at, xat in zip(job_list, images, xs, bases, xbases):
            word = (j["lgn"] | j["batch"] << 8 | j["mul"] << 24 | j["shift"] << 40 | j["zp"] << 48 | j["lo"] << 64
                    | j["hi"] << 80 | at << 96 | len(img) << 128 | xat << 160 | len(x) << 192)
            fh.write(_hex(word, 224) + "\n")
    with open(os.path.join(d, "mem.hex"), "w") as fh:
        for img in stored:
            fh.writelines(_hex(b, memw) + "\n" for b in img)
    with open(os.path.join(d, "x.hex"), "w") as fh:
        for x in xstored:
            fh.writelines(_hex(b, memw) + "\n" for b in x)
    with open(os.path.join(d, "stall.hex"), "w") as fh:
        fh.writelines(_hex(w, 8) + "\n" for w in stall_words)
    nys = sum(j["batch"] << (j["lgn"] - lge) for j in job_list)
    if depth is not None and (base > depth[0] or nx > depth[1]):
        raise InfraError(f"a job list needs {base} memory beats and {nx} activation segments under this layout; the "
                         f"environment at {point_text(point)} holds {depth[0]} and {depth[1]} (task.json `explore`: "
                         "`mem_beats`, `x_segs`)")
    return images, nys, base, nx


# ------------------------------------------------------------------------------------------------ simulation
def build(work, tag, point, sources, tb, depth, timeout=900, netlist=False, hold=0, package=None, note=None):
    """Compile the environment `tb` around `sources` at `point` into one executable, the memory's hold bound `hold`
    (HOLD_BEATS; 0: none) and the environment's directory on the include path (memtime.svh); `package`, the task's
    package of port types (task.json `package`), compiled before the environment. A Verilator diagnostic is about the
    design: (None, text). A failure of the C++ build raises InfraError. Returns (exe, None). `note` (a dict, optional)
    gets the seconds of the two steps, `verilate_s` (Verilator writes the C++) and `compile_s` (make: the C++ compiler
    and the link), and the generated C++'s size (`cpp_files`, `cpp_mb`): where a build's time goes."""
    vl = postsynth.verilator_info()[0]
    cxx = postsynth.cxx_path()
    make = postsynth.tool("make")
    d = os.path.join(work, f"{tag}_vl")
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(d)
    main = os.path.join(d, "main.cpp")
    with open(main, "w") as fh:
        fh.write(MAIN_CPP)
    obj = os.path.join(d, "obj")
    cmd = ([vl, "--cc", "--exe", "--prefix", "VEXP", "--top-module", TB_TOP, "--Mdir", obj, "--no-timing",
            "-CFLAGS", "-O1", "--x-assign", "unique", "--x-initial", "unique",
            "-Wno-fatal", "-Wno-lint", "-Wno-style", "-Wno-DECLFILENAME", "-Wno-UNOPTFLAT", "-Wno-MULTIDRIVEN"]
           + (["+define+GEMM_NETLIST"] if netlist else [])
           + [f"-G{k}={v}" for k, v in sorted(point.items())]
           + [f"-GMEMBEATS={depth[0]}", f"-GXSEGS={depth[1]}", f"-GMAXSTALL={depth[2]}", f"-GHOLD_BEATS={int(hold)}",
              "-I" + os.path.dirname(os.path.abspath(tb)), main]
           + ([os.path.abspath(package)] if package else []) + [os.path.abspath(tb)]
           + [os.path.abspath(s) for s in sources])
    env = postsynth.vl_env()
    env["CXX"] = cxx
    vspec = mspec = None
    if sandbox.policy().active:
        env = sandbox.tool_env(d, {"OBJCACHE": "", "LC_ALL": "C", "CXX": cxx})
        reads = ([os.path.abspath(s) for s in sources] + [os.path.abspath(tb), os.path.dirname(os.path.abspath(tb)), d]
                 + ([os.path.abspath(package)] if package else []))
        vspec = sandbox.tool_spec([vl], read=reads, write=[d], label="verilator")
        mspec = sandbox.tool_spec([make, cxx], read=[d], write=[d], label="make (C++ build)")
    note = {} if note is None else note
    try:
        t0 = time.time()
        c = postsynth.run_group(cmd, timeout, spec=vspec, label="verilator", env=env, cwd=d)
        note["verilate_s"] = round(time.time() - t0, 1)
        if c.returncode != 0:
            return None, "verilator rejected it: " + postsynth.error_lines(c.stderr + c.stdout)
        try:
            cpp = [os.path.getsize(os.path.join(obj, f)) for f in os.listdir(obj) if f.endswith(".cpp")]
            note["cpp_files"], note["cpp_mb"] = len(cpp), round(sum(cpp) / 1e6, 1)
        except OSError:
            pass
        t0 = time.time()
        m = postsynth.run_group([make, "-C", obj, "-f", "VEXP.mk", "-j", postsynth.VL_JOBS, "VEXP"], timeout,
                                spec=mspec, label="make (C++ build)", env=env)
        note["compile_s"] = round(time.time() - t0, 1)
    except subprocess.TimeoutExpired:
        raise InfraError(f"building the simulation model did not finish within {timeout:.0f} s")
    exe = os.path.join(obj, "VEXP")
    if m.returncode != 0 or not os.path.isfile(exe):
        raise InfraError("the C++ build of the simulation model failed (toolchain, not design): "
                         + postsynth.error_lines(m.stderr + m.stdout))
    return exe, None


def model_spec(exe, d):
    """(spec, environment) of the sandboxed model: it executes itself, reads and writes its run directory `d`, and
    nothing else. With a compiler whose runtime lies outside the system library trees (a conda compiler's
    libatomic.so.1, on a host without one: 2026-11-30), copies of exactly those runtime libraries are staged in `rt/`
    beside the model, which may read them, and the loader is pointed there: what postsynth.model_sandbox does for the
    post-synthesis model (repeated here, not shared: check/postsynth.py is one of the files the records pin)."""
    env, read = {"PATH": "/usr/bin:/bin", "LC_ALL": "C"}, [d]
    libs = postsynth.model_runtime_libs()
    if libs:
        rt = os.path.join(os.path.dirname(os.path.realpath(exe)), "rt")
        with _STAGE_LOCK:                  # two runs of one model may start at once: one copies, the other waits
            os.makedirs(rt, exist_ok=True)
            for x in libs:
                dst = os.path.join(rt, os.path.basename(x))
                if not os.path.isfile(dst):
                    shutil.copyfile(os.path.realpath(x), dst)
        env["LD_LIBRARY_PATH"] = rt
        read.append(rt)
    return sandbox.exec_spec(exe, read=read, write=[d], label="model"), env


_STAGE_LOCK = threading.Lock()


# the wall clock one result or cycle run may take, unless the point says otherwise (task.json `run_seconds`: the
# scored parameters' runs of the largest designs take longer, measured on s2)
RUN_S = 900
# the wall clock an identity run (a fixed or drawn job, the scored job) or a boundary run may take
IDENTITY_S = 5400


def run_model(exe, d, njobs, nstall, maxcyc, seed, oracle, timeout=RUN_S, memory=None, cancel=None, note=None):
    """Run the model on the stimulus in `d`: (events, SRAM rule violations). `memory`: the memory's timing
    ({"period", "tlat", "tbeat"}, ps); None: the environment's default (LAT cycles, full rate). `cancel` (a
    threading.Event, optional): setting it stops the run (Cancelled; `Runs`). `note` (a dict, optional) gets the run's
    directory, the model's seconds and the cycles it simulated."""
    cmd = [exe, f"+dir={d}", f"+njobs={njobs}", f"+nstall={nstall}", f"+maxcyc={maxcyc}",
           "+verilator+rand+reset+2", f"+verilator+seed+{seed % 2147483646 + 1}"]
    if memory:
        cmd += [f"+period={memory['period']}", f"+tlat={memory['tlat']}", f"+tbeat={memory['tbeat']}"]
    spec = None
    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C"}
    if sandbox.policy().active:
        spec, env = model_spec(exe, d)
    t0 = time.time()
    try:
        if cancel is None:
            r = postsynth.run_group(cmd, timeout, spec=spec, label="model", env=env, cwd=d)
        else:       # the same run (postsynth.run_group: sandbox.run with the spec, else the process group), stoppable
            r = sandbox.run(cmd, spec, env=env, cwd=d, timeout=timeout, kind="tool", label="model", cancel=cancel)
    except subprocess.TimeoutExpired:
        raise Reject(f"the simulation did not finish within {timeout:.0f} s")
    model_s = time.time() - t0
    postsynth.loader_failure(r)
    trace = os.path.join(d, "trace.txt")
    if r.returncode != 0 or not os.path.isfile(trace):
        raise InfraError(f"the simulation model failed (exit {r.returncode}): " + (r.stderr or r.stdout)[-600:])
    with open(trace) as fh:
        events = oracle.parse_trace(fh.read())
    rules = sorted({ln.strip() for ln in r.stdout.splitlines() if ln.startswith("SRAM-RULE")})
    if note is not None:
        note.update(run=os.path.basename(d), model_s=round(model_s, 1), cycles=events[-1][1] if events else 0)
    return events, rules


def hold_bound(task):
    """The memory's hold bound (task.json `explore.hold_beats`; 0: none, the count reported only): the most beats
    that may be due and not taken at once (decided 2026-12-01: the memory buffers nothing)."""
    return int(config(task).get("hold_beats", 0))


def held_of(events):
    """The run's most memory beats due and not taken at once (the environment's `H` line), or None without one."""
    hs = [int(e[2]) for e in events if e[0] == "H" and str(e[2]).isdigit()]
    return max(hs) if hs else None


def held_max(record):
    """The most of every `held` in a point's record (its runs, rows, the netlist's): the hold measure there."""
    if isinstance(record, dict):
        vals = [record["held"]] if isinstance(record.get("held"), int) else []
        vals += [held_max(v) for k, v in record.items() if k != "held"]
    elif isinstance(record, list):
        vals = [held_max(v) for v in record]
    else:
        return None
    vals = [v for v in vals if v is not None]
    return max(vals) if vals else None


def seed_rng(task, point, seed, what, salt=None):
    """A random source for one purpose of one seed's run, derived from sha256(salt, task, point, seed, purpose)."""
    salt = os.environ.get(SALT_ENV, "") if salt is None else salt
    text = "\0".join([salt, task, json.dumps(point, sort_keys=True), str(seed), what])
    return random.Random(int.from_bytes(hashlib.sha256(text.encode()).digest(), "big"))


def max_cycles(job_list, point, cfg, memory=None):
    """A generous bound on a run's length (a design slower than this times out); the environment counts cycles in a
    32-bit integer. A slow memory (a beat every tbeat/period cycles) stretches it."""
    work = sum((j["batch"] + 4) * (1 << 2 * (j["lgn"] - point["LGE"])) for j in job_list)
    lat = memory_lat(memory) if memory else point["LAT"]
    spread = -(-memory["tbeat"] // memory["period"]) if memory else 1
    return min(int(cfg.get("slack", 200)) * (work + 64) * (lat + spread * (1 << point["LGE"]) + 8), (1 << 31) - 1)


def shape_of(entry):
    """A job list of task.json: the oracle's word for one (`sweep`), or [scale, batch] / [scale, batch, shift] rows."""
    return entry if isinstance(entry, str) else [tuple(s) for s in entry]


def memory_text(memory):
    return (f"memory {memory['tlat']} ps to the first beat, {memory['tbeat']} ps a beat, clock {memory['period']} ps"
            if memory else "memory of LAT cycles, a beat per cycle")


# ------------------------------------------------------------------------------------------ runs at once
# The runs of a point are independent: each is a function of its own inputs (its job list and data from the oracle's
# seeded sources, its pauses, its power-up seed, the one model of the point), so the order in which they execute cannot
# change what any of them gives. They run `explore_jobs()` at a time (SVGOLF_EXPLORE_JOBS, default 2: the two CPUs a
# check is given), the largest first (at the scored parameters, the scored job) and then in the rules' order, and they
# are JUDGED in the rules' order: the first failure reported, and the record reported with it, are those of the runs
# one at a time. When a run fails, the runs the check would not have reached are stopped. With one at a time
# (SVGOLF_EXPLORE_JOBS=1) nothing runs ahead: a run starts when the check judges it, as before.
JOBS_ENV = "SVGOLF_EXPLORE_JOBS"
JOBS_DEFAULT = 2
Cancelled = sandbox.Cancelled


def explore_jobs():
    """How many simulations run at once: $SVGOLF_EXPLORE_JOBS, else JOBS_DEFAULT (at least 1)."""
    raw = os.environ.get(JOBS_ENV, "").strip()
    try:
        return max(1, int(raw)) if raw else JOBS_DEFAULT
    except ValueError:
        raise InfraError(f"${JOBS_ENV} is a whole number of simulations at once, not {raw!r}")


def job_work(rows):
    """The size of a run, for its place in the queue: sum of (batch + 4) x (N/E)^2 over (q, batch) rows."""
    return sum((b + 4) << (2 * q) for q, b, *_ in rows)


class Runs:
    """The simulations of one model: `add` queues an item (a function of its own inputs, with its size), `start` runs
    the queue `width` at a time, the largest item first and then the others in the order they were added (the rules'
    order: a failure shows as early as it would one at a time), and `get` gives an item's value or raises its
    exception when the check judges it, in the rules' order. With width 1 an item runs when it is judged. Each item
    gets a `note` (the run's directory, its seconds, the model's seconds, its cycles: the point's timing) and the
    event `cancel`, which stops it once an earlier item has failed (`close`)."""

    def __init__(self, width=None, on_done=None):
        self.width = explore_jobs() if width is None else max(1, int(width))
        self.cancel = threading.Event() if self.width > 1 else None
        self.items, self.pool, self.on_done = [], None, on_done
        self.t0 = None

    def add(self, work, fn, *args):
        self.items.append({"work": work, "fn": fn, "args": args, "fut": None, "note": {}})
        return len(self.items) - 1

    def _call(self, k):
        it = self.items[k]
        if self.cancel is not None and self.cancel.is_set():
            raise Cancelled()
        t0 = time.time()
        out = it["fn"](*it["args"], it["note"], self.cancel)
        it["note"]["seconds"] = round(time.time() - t0, 1)
        if self.on_done:
            self.on_done(it["note"])
        return out

    def start(self):
        self.t0 = time.time()
        if self.width > 1 and self.items:
            self.pool = futures.ThreadPoolExecutor(max_workers=self.width)
            big = max(range(len(self.items)), key=lambda k: (self.items[k]["work"], -k))
            for k in [big] + [k for k in range(len(self.items)) if k != big]:
                self.items[k]["fut"] = self.pool.submit(self._call, k)

    def get(self, k):
        it = self.items[k]
        try:
            return self._call(k) if it["fut"] is None else it["fut"].result()
        finally:
            it["fut"] = None                   # its value is the judge's now (a run's events can be large)
            it["judged"] = True

    def notes(self):
        """The judged items' notes, in the rules' order."""
        return [dict(it["note"]) for it in self.items if it.get("judged") and it["note"]]

    def close(self):
        """Stop what is still running (after a failure; after a pass nothing is) and wait for it."""
        if self.pool is not None:
            self.cancel.set()
            self.pool.shutdown(wait=True, cancel_futures=True)
            self.pool = None


def _judged(runs, judge):
    """Start `runs` and judge them (a function of no arguments giving the record or raising Reject); then close."""
    try:
        runs.start()
        return judge()
    finally:
        runs.close()


# --------------------------------------------------------------------------------------- the kinds of run
def results_plan(runs, task, point, exe, oracle, declare, cfg, work, tag, seeds, independence=True, shapes=None,
                 timings=None, seedpt=None, run_s=RUN_S):
    """The `results` and `independence` checks of one build, queued on `runs`: the judge (a function giving the
    record, or raising Reject). The arguments are results_runs'."""
    name = task["name"]
    seedpt = seedpt or point
    shapes = shapes or cfg["shapes"]

    def setting(seed):
        memory = timings[seed % len(timings)] if timings else None
        shape = shape_of(shapes[seed % len(shapes)])
        st = oracle.stalls(seed, cfg.get("stall_words", 4096), seed_rng(name, seedpt, seed, "stall"))
        puseed = seed_rng(name, seedpt, seed, "powerup").getrandbits(30)
        return memory, shape, st, puseed

    def first(seed, note, cancel):                  # the run itself: its record, what is wrong, its events
        memory, shape, st, puseed = setting(seed)
        job_list = oracle.jobs(point, seed, shape, seed_rng(name, seedpt, seed, "ctl"),
                               seed_rng(name, seedpt, seed, "data"))
        d = os.path.join(work, f"{tag}_s{seed}")
        images, nys, _, _ = write_stimulus(d, point, job_list, declare["layout"], st, oracle, cfg.get("_depth"))
        maxc = max_cycles(job_list, point, cfg, memory)
        events, rules = run_model(exe, d, len(job_list), len(st), maxc, puseed, oracle, memory=memory,
                                  timeout=run_s, cancel=cancel, note=note)
        bad = oracle.check_trace(point, job_list, images, events, memory) + rules
        srec = {"seed": seed, "jobs": [j["tag"] for j in job_list], "cycles": events[-1][1] if events else 0,
                "result_segments": nys, "memory": memory, "held": held_of(events)}
        return srec, bad, (oracle.control_trace(events) if independence and not bad else None)

    def second(seed, note, cancel):                 # the same run on other data: what is wrong, its control trace
        memory, shape, st, puseed = setting(seed)
        other = oracle.jobs(point, seed, shape, seed_rng(name, seedpt, seed, "ctl"),
                            seed_rng(name, seedpt, seed, "data2"), data_shift=1)
        d2 = os.path.join(work, f"{tag}_s{seed}_b")
        images2, _, _, _ = write_stimulus(d2, point, other, declare["layout"], st, oracle, cfg.get("_depth"))
        maxc = max_cycles(other, point, cfg, memory)     # the first run's: the same sizes
        ev2, rules2 = run_model(exe, d2, len(other), len(st), maxc, puseed, oracle, memory=memory, timeout=run_s,
                                cancel=cancel, note=note)
        bad2 = oracle.check_trace(point, other, images2, ev2, memory) + rules2
        return bad2, (oracle.control_trace(ev2) if not bad2 else None)

    queued = []
    for seed in seeds:
        shape = shape_of(shapes[seed % len(shapes)])
        w = job_work(shape if not isinstance(shape, str) else getattr(oracle, "sweep_shape", list)())
        queued.append((seed, runs.add(w, first, seed),
                       runs.add(w, second, seed) if independence else None))

    def judge():
        rec = {"seeds": [], "independence": independence}
        for seed, ka, kb in queued:
            srec, bad, a = runs.get(ka)
            memory = srec["memory"]
            rec["seeds"].append(srec)
            if bad:
                tags = srec["jobs"]
                said = "jobs " + ", ".join(tags) if len(tags) <= 6 else f"{len(tags)} jobs, {tags[0]} to {tags[-1]}"
                raise Reject(f"{tag}, seed {seed} ({said}; {memory_text(memory)}): " + "; ".join(bad[:4])
                             + (f" (and {len(bad) - 4} more)" if len(bad) > 4 else ""), rec)
            if independence:
                bad2, b = runs.get(kb)
                if bad2:
                    raise Reject(f"{tag}, seed {seed}, the second data set: " + "; ".join(bad2[:4]), rec)
                if a != b:
                    k = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
                    raise Reject(f"{tag}, seed {seed}: the schedule depends on the data: two runs that differ only in "
                                 f"weights and activations part at cycle {(a + b)[k][1] if a or b else 0} "
                                 f"({' '.join(map(str, a[k])) if k < len(a) else 'end'} against "
                                 f"{' '.join(map(str, b[k])) if k < len(b) else 'end'})", rec)
        return rec
    return judge


def results_runs(task, point, exe, oracle, declare, cfg, work, tag, seeds, independence=True, shapes=None,
                 timings=None, seedpt=None, run_s=RUN_S):
    """The `results` and `independence` checks of one build: a record, or Reject. `shapes`: the point's own job
    lists (None: the task's). `timings`: the point's memory timings, seed s runs under timing s mod their number (None:
    the environment's default). `seedpt`: what the random sources are keyed on (None: the point). `run_s`: the wall
    clock one run may take (`run_seconds`)."""
    runs = Runs()
    return _judged(runs, results_plan(runs, task, point, exe, oracle, declare, cfg, work, tag, seeds, independence,
                                      shapes, timings, seedpt, run_s))


def cycles_plan(runs, task, point, exe, oracle, declare, cfg, work, tag, shapes=None, timings=None, seedpt=None,
                run_s=RUN_S):
    """The `cycles` check of one build, queued on `runs`: the judge. The arguments are cycles_runs'."""
    name = task["name"]
    seedpt = seedpt or point

    def one(t, memory, k, q, batch, note, cancel):
        shape = [(q, batch)] * 4
        job_list = oracle.jobs(point, 1000 + k, shape, seed_rng(name, seedpt, k, "cyc-ctl"),
                               seed_rng(name, seedpt, k, "cyc-data"))
        for j in job_list[1:]:                                   # identical jobs: the first one's parameters
            for f in oracle.JOB_FIELDS:
                j[f] = job_list[0][f]
        st = oracle.stalls(0, 16, nominal=True)
        d = os.path.join(work, f"{tag}_t{t}_c{k}")
        images, _, _, _ = write_stimulus(d, point, job_list, declare["layout"], st, oracle, cfg.get("_depth"))
        events, rules = run_model(exe, d, len(job_list), len(st), max_cycles(job_list, point, cfg, memory),
                                  7 + k, oracle, memory=memory, timeout=run_s, cancel=cancel, note=note)
        bad = oracle.check_trace(point, job_list, images, events, memory) + rules
        return bad, oracle.job_period(events, job_list, point["LGE"]), held_of(events)

    queued = []
    for t, memory in enumerate(timings or [None]):
        for k, (q, batch) in enumerate(shapes or cfg["cycle_shapes"]):
            queued.append((memory, q, batch, runs.add(job_work([(q, batch)] * 4), one, t, memory, k, q, batch)))

    def judge():
        out = []
        for memory, q, batch, h in queued:
            bad, per, held = runs.get(h)
            if bad:
                raise Reject(f"{tag}, nominal timing, 4 jobs of N = E*{1 << q}, batch {batch} ({memory_text(memory)}): "
                             + "; ".join(bad[:4]))
            row = {"lgn": point["LGE"] + q, "batch": batch, "memory": memory, "measured": per, "held": held}
            if len(per) != 3 or per[1] != per[2]:
                raise Reject(f"{tag}: the cycles per job are not steady at N = E*{1 << q}, batch {batch} "
                             f"({memory_text(memory)}): consecutive jobs' job_done are {per} cycles apart")
            if declare.get("cycles") is not None:
                row["declared"] = cycles_at(declare, point, point["LGE"] + q, batch, memory)
                if row["declared"] != per[2]:
                    raise Reject(f"{tag}: the declared cycle formula gives {row['declared']} at N = {1 << row['lgn']}, "
                                 f"batch {batch}, E = {1 << point['LGE']}, LAT = {point['LAT']}, "
                                 f"{memory_text(memory)}; the simulation measures {per[2]}")
            out.append(row)
        return out
    return judge


def cycles_runs(task, point, exe, oracle, declare, cfg, work, tag, shapes=None, timings=None, seedpt=None,
                run_s=RUN_S):
    """The `cycles` check of one build: identical jobs back to back at nominal timing, at every memory timing of the
    point (`timings`; None: the environment's default). `shapes`: the point's own [scale, batch] list (None: the
    task's). `run_s`: the wall clock one run may take (`run_seconds`)."""
    runs = Runs()
    return _judged(runs, cycles_plan(runs, task, point, exe, oracle, declare, cfg, work, tag, shapes, timings, seedpt,
                                     run_s))


def identity_plan(runs, task, point, exe, oracle, declare, cfg, work, tag, job, memory=None,
                  timeout=IDENTITY_S, seedpt=None, what="the scored job"):
    """One job twice back to back at nominal timing, with identity weights and random activations (the reference's
    sums are then the activations, so a job of any size is cheap to judge), queued on `runs`: the judge, which gives
    the row or raises Reject (identity_run)."""
    name = task["name"]
    seedpt = seedpt or point
    q, batch = job["lgn"] - point["LGE"], job["batch"]

    def one(note, cancel):
        declared = cycles_at(declare, point, job["lgn"], batch, memory) if declare.get("cycles") is not None else None
        salt = "scored" if what == "the scored job" else f"draw-{job['lgn']}-{batch}"
        first = oracle.jobs(point, 0, [(q, batch, 15)], seed_rng(name, seedpt, 0, f"{salt}-ctl"),
                            seed_rng(name, seedpt, 0, f"{salt}-data"))[0]
        if first["tag"].split("-")[0] != "identity":
            raise InfraError("the oracle's job at shift 15 is not an identity job (an identity-weight run needs one)")
        job_list = [first, dict(first)]                              # the same job again: the same weights and vectors
        st = oracle.stalls(0, 16, nominal=True)
        d = os.path.join(work, tag)
        images, _, _, _ = write_stimulus(d, point, job_list, declare["layout"], st, oracle, cfg.get("_depth"))
        # two jobs take about twice the declared count; a run that is not done after two and a half times it has failed
        maxc = (min(2 * declared + declared // 2 + 100000, (1 << 31) - 1) if declared
                else max_cycles(job_list, point, cfg, memory))
        events, rules = run_model(exe, d, len(job_list), len(st), maxc, 11, oracle, timeout=timeout, memory=memory,
                                  cancel=cancel, note=note)
        bad = oracle.check_trace(point, job_list, images, events, memory) + rules
        beats = oracle.beats_per_job(events)
        return (declared, bad, oracle.job_period(events, job_list, point["LGE"]), events[-1][1] if events else 0,
                held_of(events), beats[1] if len(beats) == 2 else None)

    h = runs.add(job_work([(q, batch)] * 2), one)

    def judge():
        declared, bad, per, run_cycles, held, weight_beats = runs.get(h)
        said = (f"N = {1 << job['lgn']}, batch {batch}, E = {1 << point['LGE']}, LAT = {point['LAT']}, "
                f"{memory_text(memory)}")
        if bad:
            raise Reject(f"{tag}, {what} ({said}, identity weights, nominal timing), twice: " + "; ".join(bad[:4]))
        row = {"lgn": job["lgn"], "batch": batch, "weights": "identity", "memory": memory, "measured": per,
               "run_cycles": run_cycles, "held": held, "weight_beats": weight_beats}
        if len(per) != 1:
            raise Reject(f"{tag}: the cycles of {what} could not be measured (two jobs, {len(per)} intervals)")
        if declared is not None:
            row["declared"] = declared
            if declared != per[0]:
                more = ("" if what == "the scored job" else
                        ". A formula describes the design at every legal job, not only at the checked shapes")
                raise Reject(f"{tag}: the declared cycle formula gives {declared} at {what} ({said}); the "
                             f"simulation of that job measures {per[0]}" + more)
        return row
    return judge


def identity_run(task, point, exe, oracle, declare, cfg, work, tag, job, memory=None, timeout=IDENTITY_S,
                 seedpt=None, what="the scored job"):
    """One job twice back to back at nominal timing, with identity weights and random activations (the reference's
    sums are then the activations, so a job of any size is cheap to judge): every result right, and the cycles from
    the first job's job_done to the second's equal to the declared formula. A row, or Reject; the row also gives the
    weights' beats the second job read (`weight_beats`)."""
    runs = Runs(1)
    return _judged(runs, identity_plan(runs, task, point, exe, oracle, declare, cfg, work, tag, job, memory, timeout,
                                       seedpt, what))


def scored_job_plan(runs, task, point, exe, oracle, declare, cfg, work, tag, job=None, timeout=IDENTITY_S,
                    memory=None, seedpt=None):
    """The scored job's run (scored_job_run), queued on `runs`: the judge."""
    return identity_plan(runs, task, point, exe, oracle, declare, cfg, work, f"{tag}_scored",
                         job or task["scoring"]["job"], memory, timeout, seedpt)


def scored_job_run(task, point, exe, oracle, declare, cfg, work, tag, job=None, timeout=IDENTITY_S,
                   memory=None, seedpt=None):
    """The SCORED JOB itself (task.json `scoring.job`; `job` overrides it in tests), twice back to back at nominal
    timing, with identity weights: every result right, and its cycles equal to the declared formula there. The job the
    score is about is run, not extrapolated; what the run does not show is the arithmetic on dense weights at this size
    (the other runs show it on smaller jobs)."""
    runs = Runs(1)
    return _judged(runs, scored_job_plan(runs, task, point, exe, oracle, declare, cfg, work, tag, job, timeout, memory,
                                         seedpt))


def draws(task, point, cfg, pt, timings, seedpt):
    """The jobs a point runs with identity weights besides its cycle shapes: its fixed `identity_shapes` ([scale,
    batch]), then `count` jobs drawn from the run's salted source (`pt["draws"]`, else the task's `explore.draws`). A
    drawn job's scale is uniform over the legal ones and its batch uniform from 1 to the most that keeps
    batch x (N/E)^2 within the work bound (the point's `work`, else the task's `work_per_entry` x E), a job within a
    store (`_store`, the oracle's STORE_SEGS, when the task has stores) and its activations within the environment's
    depth. Each job takes one of the point's
    memory timings. [(lgn, batch, memory)]."""
    lge, xdepth = point["LGE"], (cfg.get("_depth") or (1 << 18, 1 << 16))[1]
    out = [(lge + q, b, timings[k % len(timings)] if timings else None)
           for k, (q, b) in enumerate(pt.get("identity_shapes", []))]
    spec = dict(cfg.get("draws") or {}, **(pt.get("draws") or {}))
    count = int(spec.get("count", 0))
    budget = int(spec["work"]) if "work" in spec else int(spec.get("work_per_entry", 0)) << lge
    if not count or not budget:
        return out
    rng = seed_rng(task["name"], seedpt, 0, "draws")
    for _ in range(count):
        q = rng.getrandbits(8) % 6
        top = max(1, min(65535, budget >> (2 * q), xdepth >> q, (cfg.get("_store") or 1 << 30) >> q))
        batch = 1 + rng.getrandbits(32) % top
        memory = timings[rng.getrandbits(8) % len(timings)] if timings else None
        out.append((lge + q, batch, memory))
    return out


def boundary_plan(runs, task, point, exe, oracle, declare, cfg, work, tag, pt, timings, seedpt,
                  timeout=IDENTITY_S):
    """The boundary rows (boundary_runs), queued on `runs`: the judge."""
    memory = timings[0] if timings else None

    def one(q, note, cancel):
        job_list = oracle.boundary_jobs(point, q)
        st = oracle.stalls(7, cfg.get("stall_words", 4096), seed_rng(task["name"], seedpt, 0, f"boundary-{q}"))
        d = os.path.join(work, f"{tag}_bnd{q}")
        images, _, _, _ = write_stimulus(d, point, job_list, declare["layout"], st, oracle, cfg.get("_depth"))
        puseed = seed_rng(task["name"], seedpt, 0, f"boundary-powerup-{q}").getrandbits(30)
        events, rules = run_model(exe, d, len(job_list), len(st), max_cycles(job_list, point, cfg, memory),
                                  puseed, oracle, timeout=timeout, memory=memory, cancel=cancel, note=note)
        bad = oracle.check_trace(point, job_list, images, events, memory) + rules
        return bad, [j["tag"] for j in job_list], events[-1][1] if events else 0, held_of(events)

    queued = [(q, runs.add(job_work([(q, 1)] * 7), one, q)) for q in pt.get("boundary") or []]

    def judge():
        rows = []
        for q, h in queued:
            bad, tags, cycles, held = runs.get(h)
            if bad:
                raise Reject(f"{tag}, the boundary rows at N = {1 << (point['LGE'] + q)} ({len(tags)} jobs, every "
                             f"row's sum on a decision edge of the output stage; {memory_text(memory)}): "
                             + "; ".join(bad[:4]) + (f" (and {len(bad) - 4} more)" if len(bad) > 4 else ""))
            rows.append({"q": q, "jobs": tags, "cycles": cycles, "held": held})
        return rows
    return judge


def boundary_runs(task, point, exe, oracle, declare, cfg, work, tag, pt, timings, seedpt, timeout=IDENTITY_S):
    """The boundary rows (oracle.boundary_jobs, decided 2026-12-01) at each scale of the point's `boundary` list: one
    run of the jobs back to back under random pauses, every result checked (`timeout`: the wall clock a run may take,
    an identity run's; seven jobs of 1,024 rows at the scored parameters are long for a slow model). A list of rows,
    or Reject."""
    runs = Runs()
    return _judged(runs, boundary_plan(runs, task, point, exe, oracle, declare, cfg, work, tag, pt, timings, seedpt,
                                       timeout))


def drawn_plan(runs, task, point, exe, oracle, declare, cfg, work, tag, pt, timings, seedpt):
    """The drawn jobs (drawn_runs), queued on `runs`: the judge."""
    fixed = len(pt.get("identity_shapes", []))
    queued = [identity_plan(runs, task, point, exe, oracle, declare, cfg, work, f"{tag}_d{k}",
                            {"lgn": lgn, "batch": batch}, memory, seedpt=seedpt,
                            what="a fixed identity job" if k < fixed else "a drawn job")
              for k, (lgn, batch, memory) in enumerate(draws(task, point, cfg, pt, timings, seedpt))]

    def judge():
        return [dict(j(), drawn=k >= fixed) for k, j in enumerate(queued)]
    return judge


def drawn_runs(task, point, exe, oracle, declare, cfg, work, tag, pt, timings, seedpt):
    """The cycle formula against the measured cycles at the drawn jobs (`draws`), each run as two identical jobs with
    identity weights (`identity_run`). A list of rows, or Reject."""
    runs = Runs()
    return _judged(runs, drawn_plan(runs, task, point, exe, oracle, declare, cfg, work, tag, pt, timings, seedpt))


def point_text(point):
    return ",".join(f"{k}={v}" for k, v in sorted(point.items()))


def config(task):
    cfg = task.get("explore")
    if not isinstance(cfg, dict) or not cfg.get("points"):
        raise InfraError("task.json `explore` names no points")
    return cfg


def package_path(task_dir, task):
    """The task's package of port types (task.json `package`, decided 2026-12-02: gemm's ports are grouped with packed
    structs), or None: a file of the task, read before an entry's design by every tool the check runs."""
    rel = task.get("package")
    if rel is None:
        return None
    path = os.path.join(task_dir, rel)
    if not os.path.isfile(path):
        raise InfraError(f"task.json `package`: no file {rel}")
    return path


def declared_packages(text, name="design.sv"):
    """The names of the packages a design text declares, read with the approved parser (pyslang's syntax tree; a text
    of one declaration is that declaration's tree, else a compilation unit of members)."""
    from pyslang import syntax
    root = syntax.SyntaxTree.fromText(text, name).root
    members = root.members if root.kind == syntax.SyntaxKind.CompilationUnit else [root]
    return [m.header.name.valueText for m in members if m.kind == syntax.SyntaxKind.PackageDeclaration]


def package_name(path):
    """The name the package file declares (`package NAME;`)."""
    with open(path) as fh:
        names = declared_packages(fh.read(), os.path.basename(path))
    if len(names) != 1:
        raise InfraError(f"{os.path.basename(path)} must declare exactly one package (it declares {len(names)})")
    return names[0]


def load_oracle(task_dir, task):
    path = os.path.join(task_dir, task.get("oracle") or "oracle.py")
    spec = importlib.util.spec_from_file_location(f"svgolf_explore_oracle_{task['name']}", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def lat_range(task):
    """(least, largest) LAT of task.json `parameters` (a range written `1 <= LAT <= 1024`)."""
    for p in task.get("parameters", []):
        if p.get("name") == "LAT":
            m = re.fullmatch(r"\s*(\d+)\s*<=\s*LAT\s*<=\s*(\d+)\s*", p.get("range", ""))
            if m:
                return int(m.group(1)), int(m.group(2))
    raise InfraError("task.json `parameters` gives no range `lo <= LAT <= hi`")


def scored_memory(task, period):
    """The memory's timing at the scored parameters for clock period `period` (ps): task.json `scoring.memory`."""
    m = task["scoring"]["memory"]
    return {"period": int(period), "tlat": int(m["tlat_ps"]), "tbeat": int(m["tbeat_ps"])}


def notional_period(task):
    """The period a run without a measured or declared one uses for the scored parameters: T_BEAT (a preview)."""
    return int(task["scoring"]["memory"]["tbeat_ps"])


def scored_params(task, period):
    """The scored parameters at clock period `period`: task.json `scoring.params` with LAT = ceil(T_LAT / period).
    Raises ValueError when that LAT is outside the parameter's range."""
    lat = memory_lat(scored_memory(task, period))
    lo, hi = lat_range(task)
    if not lo <= lat <= hi:
        raise ValueError(f"at a clock period of {period} ps the memory's first beat is {lat} cycles away, outside the "
                         f"parameter's range {lo} <= LAT <= {hi}")
    return dict(task["scoring"]["params"], LAT=lat)


def point_setup(task, pt, period):
    """(parameters, memory timings, seed key) of one check point `pt`. A point marked `"memory": "scored"` is the scored
    parameters at clock period `period`, with one timing (the memory at that period) and its random sources keyed on
    LGE alone, so that every entry sees the same jobs there; any other point keeps its own LAT and runs under the
    task's notional timings (`explore.timings`: [period, ps short of LAT whole periods, tbeat])."""
    cfg = config(task)
    if pt.get("memory") == "scored":
        params = scored_params(task, period)
        return params, [scored_memory(task, period)], {"LGE": params["LGE"]}
    params = dict(pt["params"])
    timings = []
    for per, short, tbeat in pt.get("timings", cfg.get("timings", [])):
        mem = {"period": int(per), "tlat": int(per) * params["LAT"] - int(short), "tbeat": int(tbeat)}
        if memory_lat(mem) != params["LAT"]:
            raise InfraError(f"task.json: the timing {[per, short, tbeat]} gives LAT {memory_lat(mem)} at a point of "
                             f"LAT {params['LAT']}")
        timings.append(mem)
    return params, timings or None, params


def points_at(task, period):
    """The parameters of every check point, the scored ones at clock period `period`."""
    return [point_setup(task, pt, period)[0] for pt in config(task)["points"]]


def _speed_line(log, point, declare, job, memory):
    """The `on_done` of a point's runs that says once, from the first run of at least 10 s of the model, how fast the
    model simulates and so about how long the scored job `job` (None: none at this point) takes: twice the declared
    formula's cycles (none declared: nothing said)."""
    said = []
    try:
        cycles = 2 * cycles_at(declare, point, job["lgn"], job["batch"], memory) if job and declare.get("cycles") else 0
    except ValueError:
        cycles = 0

    def on_done(note):
        if said or not cycles or not note.get("cycles") or note.get("model_s", 0) < 10 or \
                str(note.get("run", "")).endswith("_scored"):
            return
        said.append(1)
        rate = note["cycles"] / note["model_s"]
        log(f"explore: {point_text(point)}: the model simulated {note['cycles']:,} cycles in {note['model_s']} s "
            f"({rate:,.0f} a second): the scored job's {cycles:,} cycles (twice the declared formula) take about "
            f"{cycles / rate / 60:,.0f} minutes at that speed"
            + (f", more than the {IDENTITY_S:,} s a run may take" if cycles / rate > IDENTITY_S else ""))
    return on_done


def timing_line(point, t):
    """The stderr line of a point's timing (its record's `timing`): the build, the runs, the longest run."""
    runs = t.get("runs") or []
    top = max(runs, key=lambda r: r.get("seconds", 0), default=None)
    b = t["build"]
    line = (f"explore: {point_text(point)}: time: the build {b['seconds']} s (Verilator {b.get('verilate_s')} s, the "
            f"compile {b.get('compile_s')} s); {len(runs)} runs in {t.get('runs_seconds')} s, {t.get('jobs')} at a "
            f"time, {sum(r.get('seconds', 0) for r in runs):.0f} s in all")
    if top:
        line += (f"; the longest, {top.get('run')}, {top.get('seconds')} s ({top.get('cycles', 0):,} cycles"
                 + (f", {top['cycles'] / top['model_s']:,.0f} a second)" if top.get("model_s") else ")"))
    return line


def run(task_dir, task, sv, declare, work, netlists=None, log=lambda *a: None, scored_job=True, period=None,
        period_source=None):
    """Every simulation check of the design `sv` (the canonical text) under `declare`. `scored_job` False leaves out
    the run of the scored job (minutes; it belongs to the score: check.py --no-score), and the record says so.

    `period`: the clock period (ps) the scored parameters run at, the EFFECTIVE period (check.py: the larger of the
    declared and the measured composed one); None: the declared `period_ps`, else T_BEAT, said as a preview.
    `period_source` says which, for the record.

    `netlists`: {point text: path of the netlist the pinned passes wrote at that point} for the points marked
    `netlist` (None: the netlist runs are skipped, and the record says so). Returns the record; raises Reject
    (the design's fault) or InfraError."""
    cfg = config(task)
    oracle = load_oracle(task_dir, task)
    if period is None:
        period, period_source = ((declare["period_ps"], "declared") if declare.get("period_ps")
                                 else (notional_period(task), "notional"))
    tb = os.path.join(task_dir, cfg.get("env", "env/tb.sv"))
    package = package_path(task_dir, task)
    sram = os.path.join(work, "sram_models.sv")
    with open(sram, "w") as fh:
        fh.write(sram_models("sim"))
    hold = hold_bound(task)
    rec = {"points": [], "verilator": postsynth.verilator_info()[1],
           "scored_period": {"period_ps": int(period), "source": period_source or "given"}, "hold_beats": hold}
    if period_source == "notional":
        rec["scored_period"]["note"] = (f"no measured or declared period: the scored parameters ran at a notional "
                                        f"{period} ps (T_BEAT), so their cycle counts are a preview")
    for k, pt in enumerate(cfg["points"]):
        try:
            point, timings, seedpt = point_setup(task, pt, period)
        except ValueError as e:
            raise Reject(str(e), rec)
        tag = f"p{k}"
        t0 = time.time()
        log(f"explore: {point_text(point)}: build")
        depth = (int(pt.get("mem_beats", cfg.get("mem_beats", 1 << 18))),          # a point may need a deeper memory
                 int(pt.get("x_segs", cfg.get("x_segs", 1 << 16))), int(cfg.get("stall_words", 4096)))
        cfg = dict(cfg, _depth=depth[:2], _store=getattr(oracle, "STORE_SEGS", None))
        bnote = {}
        exe, why = build(work, tag, point, [sv, sram], tb, depth, hold=hold, package=package, note=bnote)
        if exe is None:
            raise Reject(f"at {point_text(point)}: {why}", rec)
        prec = {"params": point, "timings": timings, "build_seconds": round(time.time() - t0, 1)}
        prec["timing"] = {"build": dict(bnote, seconds=prec["build_seconds"])}
        rec["points"].append(prec)
        seeds = list(range(int(pt.get("seeds", cfg.get("seeds", 4)))))
        run_s = int(pt.get("run_seconds", cfg.get("run_seconds", RUN_S)))
        the_job = ((pt["scored_job"] if isinstance(pt["scored_job"], dict) else task["scoring"]["job"])
                   if pt.get("scored_job") else None)
        sjob = the_job if scored_job else None                   # run here; a cheap check only says its time
        runs = Runs(on_done=_speed_line(log, point, declare, the_job, timings[0] if timings else None))
        try:
            j_res = results_plan(runs, task, point, exe, oracle, declare, cfg, work, tag, seeds,
                                 shapes=pt.get("shapes"), timings=timings, seedpt=seedpt, run_s=run_s)
            j_cyc = cycles_plan(runs, task, point, exe, oracle, declare, cfg, work, tag, pt.get("cycle_shapes"),
                                timings=timings, seedpt=seedpt, run_s=run_s)
            j_draw = drawn_plan(runs, task, point, exe, oracle, declare, cfg, work, tag, pt, timings, seedpt)
            j_bnd = (boundary_plan(runs, task, point, exe, oracle, declare, cfg, work, tag, pt, timings, seedpt)
                     if pt.get("boundary") else None)
            j_sc = (scored_job_plan(runs, task, point, exe, oracle, declare, cfg, work, tag, sjob if
                                    isinstance(pt["scored_job"], dict) else None,
                                    memory=timings[0] if timings else None, seedpt=seedpt) if sjob else None)
            b = prec["timing"]["build"]
            log(f"explore: {point_text(point)}: built in {b['seconds']} s (Verilator {b.get('verilate_s')} s, "
                f"{b.get('cpp_files')} C++ files of {b.get('cpp_mb')} MB, the compile {b.get('compile_s')} s); "
                f"{len(runs.items)} runs, {runs.width} at a time, the largest first"
                + ("" if not sjob else ": the scored job, twice, among the first (minutes)"))
            runs.start()
            prec["results"] = j_res()
            prec["cycles"] = j_cyc()
            log(f"explore: {point_text(point)}: drawn jobs")
            prec["draws"] = j_draw()
            if j_bnd:
                log(f"explore: {point_text(point)}: boundary rows")
                prec["boundary"] = j_bnd()
            if pt.get("scored_job") and not scored_job:
                prec["scored_job"] = {"skipped": "the scored job's run comes with the score"}
            elif j_sc:
                log(f"explore: {point_text(point)}: the scored job, twice (minutes)")
                prec["scored_job"] = j_sc()
        except Reject as r:
            raise Reject(f"at {point_text(point)}: {r.msg}", rec)
        finally:
            runs.close()
        prec["timing"].update(jobs=runs.width, runs_seconds=round(time.time() - runs.t0, 1), runs=runs.notes())
        log(timing_line(point, prec["timing"]))
        if pt.get("netlist"):
            nl = (netlists or {}).get(point_text(point))
            if nl is None:
                prec["netlist"] = {"skipped": "no netlist was given (the score stage makes it)"}
            else:
                t1 = time.time()
                log(f"explore: {point_text(point)}: the netlist")
                nexe, why = build(work, tag + "n", point, [nl, postsynth.simcells(), sram], tb, depth, timeout=1800,
                                  netlist=True, hold=hold, package=package)
                if nexe is None:
                    raise InfraError(f"the scored netlist at {point_text(point)} does not compile: {why}")
                nseeds = seeds[:int(pt.get("netlist_seeds", 2))]
                try:
                    prec["netlist"] = results_runs(task, point, nexe, oracle, declare, cfg, work, tag + "n", nseeds,
                                                   independence=False, shapes=pt.get("shapes"), timings=timings,
                                                   seedpt=seedpt)
                except Reject as r:
                    raise Reject(f"the scored netlist at {point_text(point)}: {r.msg}", rec)
                prec["netlist"]["build_seconds"] = round(time.time() - t1, 1)
        prec["seconds"] = round(time.time() - t0, 1)
        prec["held_max"] = held_max({k: v for k, v in prec.items() if k != "held_max"})
        log(f"explore: {point_text(point)}: ok [{prec['seconds']} s]")
    rec["held_max"] = held_max(rec["points"])
    return rec


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("task_dir")
    ap.add_argument("design")
    ap.add_argument("--declare")
    ap.add_argument("--work")
    ap.add_argument("--keep", action="store_true")
    ap.add_argument("--no-scored-job", action="store_true", help="leave out the run of the scored job (minutes)")
    ap.add_argument("--period-ps", type=int, help="the clock period the scored parameters run at (default: the "
                    "declared period_ps, else T_BEAT as a preview)")
    args = ap.parse_args(argv)
    with open(os.path.join(args.task_dir, "task.json")) as fh:
        task = json.load(fh)
    oracle = load_oracle(args.task_dir, task)
    declare, why = load_declare(args.declare, oracle)
    if declare is None:
        print(json.dumps({"ok": False, "error": why}, indent=2))
        return 1
    work = os.path.abspath(args.work) if args.work else tempfile.mkdtemp(prefix="svgolf-explore-")
    os.makedirs(work, exist_ok=True)
    try:
        rec = run(args.task_dir, task, args.design, declare, work, log=lambda *a: print(*a, file=sys.stderr, flush=True),
                  scored_job=not args.no_scored_job, period=args.period_ps,
                  period_source="argument" if args.period_ps else None)
        print(json.dumps({"ok": True, "explore": rec}, indent=2))
        return 0
    except Reject as r:
        print(json.dumps({"ok": False, "error": r.msg, "explore": r.record}, indent=2))
        return 1
    except (InfraError, postsynth.InfraError) as e:
        print(json.dumps({"ok": False, "infrastructure": str(e)}, indent=2))
        return 3
    finally:
        if not (args.keep or args.work):
            shutil.rmtree(work, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
