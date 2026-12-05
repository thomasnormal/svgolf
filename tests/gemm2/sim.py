"""Build and run gemm2's environment (tasks/gemm2/env/tb.sv) around a design, for tests/gemm2/test_gemm2.py: Verilator
5 as the check uses it (random power-up state, `--x-initial unique`), and Icarus where it is cheap. No sandbox: the
check's own runner comes with the checker's integration; this is the tests' harness."""
import os
import random
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SVGOLF = os.path.dirname(os.path.dirname(HERE))
TASK_DIR = os.path.join(SVGOLF, "tasks", "gemm2")
ENV = os.path.join(TASK_DIR, "env")
TB = os.path.join(ENV, "tb.sv")
GEMM_ENV = os.path.join(SVGOLF, "tasks", "gemm", "env")        # memtime.svh: the memory's time, one file for both
PKG = os.path.join(TASK_DIR, "gemm2_pkg.sv")                     # the port types, compiled before the environment
for _p in (os.path.join(SVGOLF, "check"), os.path.join(SVGOLF, "score")):
    if _p not in sys.path:
        sys.path.insert(0, _p)
import explore  # noqa: E402

ORACLE = explore.load_oracle(TASK_DIR, {"name": "gemm2", "oracle": "oracle.py"})
DESIGNS = os.path.join(HERE, "designs")
VL_FLAGS = ["--no-timing", "-CFLAGS", "-O1", "--x-assign", "unique", "--x-initial", "unique", "-Wno-fatal",
            "-Wno-lint", "-Wno-style", "-Wno-DECLFILENAME", "-Wno-UNOPTFLAT", "-Wno-MULTIDRIVEN"]


def have_verilator():
    return shutil.which("verilator") is not None and shutil.which("make") is not None


def have_icarus():
    return shutil.which("iverilog") is not None and shutil.which("vvp") is not None


class Build:
    """One compiled environment: `run` it on stimulus directories."""

    def __init__(self, exe, sim, params):
        self.exe, self.sim, self.params = exe, sim, params

    def run(self, d, njobs, nstall, maxcyc, gseed=1, memory=None, powerup=1, timeout=1800):
        args = [f"+dir={d}", f"+njobs={njobs}", f"+nstall={nstall}", f"+maxcyc={maxcyc}", f"+gseed={gseed}"]
        if memory:
            args += [f"+period={memory['period']}", f"+tlat={memory['tlat']}", f"+tbeat={memory['tbeat']}"]
        if self.sim == "verilator":
            cmd = [self.exe] + args + ["+verilator+rand+reset+2", f"+verilator+seed+{powerup % 2147483646 + 1}"]
        else:
            cmd = [shutil.which("vvp"), "-n", self.exe] + args
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, cwd=d)
        trace = os.path.join(d, "trace.txt")
        if r.returncode != 0 or not os.path.isfile(trace):
            raise RuntimeError(f"the simulation failed (exit {r.returncode}): {(r.stderr or r.stdout)[-800:]}")
        with open(trace) as fh:
            return ORACLE.parse_trace(fh.read())


def build(work, tag, params, sources, defines=(), top="gemm2_tb", tb=TB, sim="verilator", timeout=1200):
    """Compile `tb` around `sources` with the environment's parameters `params` (and `defines`)."""
    d = os.path.join(work, f"{tag}_{sim}")
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(d)
    srcs = [PKG, os.path.abspath(tb)] + [os.path.abspath(s) for s in sources]
    if sim == "icarus":
        wrap = os.path.join(d, "top.sv")
        srcs = [PKG, wrap] + srcs[1:]
        decl = ", ".join(f"parameter int {k} = {v}" for k, v in sorted(params.items()))
        pass_ = ", ".join(f".{k}({k})" for k in sorted(params))
        with open(wrap, "w") as fh:
            fh.write(f"module icarus_top #({decl});\n  logic clk = 1'b0;\n  always #1 clk = ~clk;\n"
                     f"  {top} #({pass_}) tb (.clk(clk));\nendmodule\n")
        exe = os.path.join(d, "sim.vvp")
        cmd = ([shutil.which("iverilog"), "-g2012", "-I", ENV, "-I", GEMM_ENV, "-s", "icarus_top", "-o", exe]
               + [f"-D{x}" for x in defines] + srcs)
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        if r.returncode != 0:
            raise RuntimeError("iverilog: " + (r.stderr + r.stdout)[-1500:])
        return Build(exe, "icarus", params)
    main = os.path.join(d, "main.cpp")
    with open(main, "w") as fh:
        fh.write(explore.MAIN_CPP)
    obj = os.path.join(d, "obj")
    cmd = ([shutil.which("verilator"), "--cc", "--exe", "--prefix", "VEXP", "--top-module", top, "--Mdir", obj]
           + VL_FLAGS + ["-I" + ENV, "-I" + GEMM_ENV] + [f"+define+{x}" for x in defines]
           + [f"-G{k}={v}" for k, v in sorted(params.items())] + [main] + srcs)
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, cwd=d)
    if r.returncode != 0:
        raise RuntimeError("verilator: " + (r.stderr + r.stdout)[-1500:])
    m = subprocess.run(["make", "-C", obj, "-f", "VEXP.mk", "-j", "2", "VEXP"], capture_output=True, text=True,
                       timeout=timeout)
    exe = os.path.join(obj, "VEXP")
    if m.returncode != 0 or not os.path.isfile(exe):
        raise RuntimeError("the C++ build failed: " + (m.stderr + m.stdout)[-1500:])
    return Build(exe, "verilator", params)


def env_params(point, wbeats=1 << 18, abeats=1 << 17, rbeats=1 << 17, maxjobs=128, hold=0, hold_w=0):
    return {"LGE": point["LGE"], "LGR": point["LGR"], "LAT": point["LAT"], "WBEATS": wbeats, "ABEATS": abeats,
            "RBEATS": rbeats, "MAXJOBS": maxjobs, "MAXSTALL": 4096, "HOLD_BEATS": hold, "HOLD_WBEATS": hold_w}


def max_cycles(point, job_list, memory=None):
    """A generous bound on the toy's run (it fetches a memory row per beat of every product): a slower design times
    out."""
    e, r = 1 << point["LGE"], 1 << point["LGR"]
    mem = ORACLE.memory_times(point, memory)
    lat = -(-mem["tlat"] // mem["period"])
    spread = -(-mem["tbeat"] // mem["period"])
    work = 0
    for j in job_list:
        n = 1 << j["lgn"]
        words = -(-n * j["batch"] // (e * r)) * e * r
        work += words * (2 * (n // e) + 1) * (lat + spread * r + 12)
    return min(8 * work + 200000, (1 << 31) - 1)


class Run:
    """One run's facts: its events, its dumps, the judge's words."""

    def __init__(self, events, dumps, bad, info):
        self.events, self.dumps, self.bad, self.info = events, dumps, bad, info


def run_jobs(b, d, point, job_list, decl, stall_words, gseed=1, memory=None, powerup=1, maxcyc=None, judge=True):
    """Write the stimulus for `job_list` into `d`, run the build `b`, judge the run (oracle `check_trace`)."""
    shutil.rmtree(d, ignore_errors=True)
    p = b.params
    info = ORACLE.stimulus_files(d, point, job_list, decl, stall_words, depth=(p["WBEATS"], p["ABEATS"], p["RBEATS"]))
    events = b.run(d, len(job_list), len(stall_words), maxcyc or max_cycles(point, job_list, memory), gseed, memory,
                   powerup)
    dumps = ORACLE.read_dumps(d, len(job_list))
    bad = ORACLE.check_trace(point, job_list, decl, info, events, dumps, memory, gseed) if judge else None
    return Run(events, dumps, bad, info)


def rng(*key):
    return random.Random("gemm2-test-" + "-".join(map(str, key)))
