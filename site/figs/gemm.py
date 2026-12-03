"""The exploration task gemm's own figure (2026-12-03): what the task gives and what an entry builds, drawn from no
design (figs/__init__.py, "A FIGURE OF THE TASK"). The owner, of the figure the task page showed before, fip's machine:
"is this a part of the task, or just an explanation of one of the solutions?" That figure is now on fip's own page
(content/tasks/gemm.json `entry_figures`); this one is the task's.

THE MODEL restates three files of tasks/gemm/: the ports of task.json (name, direction, width, the package type),
grouped by what each connects to as README.md's interface table groups them, in the order of the module header in
RULES.md; the fields of gemm_pkg.sv's three packed structs, in bit order, most significant first; the memory's two
constants, the scored parameters and the scored job of task.json. The figure is bound to the package by its sha256
(`GEMM_PKG`: a changed package fails the build until the figure is checked against it again) and checked against
task.json at every build (`problems`); tests/site/test_figures.py checks the model against all three files and the
README's and the rules' texts.
"""
import json
import os

from . import register
from .svg import Drawing

GEMM_PKG = "c08efea6bf38b2509353d07ead0af5f79ca075867a94fa923245eac798a0d9ff"   # tasks/gemm/gemm_pkg.sv
LGE = 7                                    # the scored parameters (task.json `scoring.params`)
SCORED = f"LGE = {LGE}"
TLAT_PS, TBEAT_PS = 40000, 1875            # task.json `scoring.memory`
JOB = {"lgn": 12, "batch": 4096}           # task.json `scoring.job`
SEG = "16*2**LGE"                          # a data bus's width in task.json: a beat or a segment, 16 E bits
# gemm_pkg.sv's packed structs: each field and its width, the first the most significant
STRUCTS = {
    "job_t": (("lgn", 4), ("batch", 16), ("mul", 16), ("shift", 6), ("zp", 16), ("lo", 16), ("hi", 16)),
    "burst_t": (("addr", 32), ("len", 24)),
    "seg_t": (("vec", 16), ("seg", 5)),
}
# the ports in the module header's order (RULES.md), grouped by the part of the environment each connects to:
# (group, [(name, "in" | "out", width as task.json writes it, package type or None)])
GROUPS = (
    ("env", [("clk", "in", "1", None), ("rst", "in", "1", None), ("job_valid", "in", "1", None),
             ("job", "in", "90", "job_t"), ("job_ready", "out", "1", None), ("job_done", "out", "1", None)]),
    ("weights", [("rq_valid", "out", "1", None), ("rq", "out", "56", "burst_t"), ("rq_ready", "in", "1", None),
                 ("rd_valid", "in", "1", None), ("rd_data", "in", SEG, None), ("rd_ready", "out", "1", None)]),
    ("x", [("x_rd", "out", "1", None), ("x_addr", "out", "21", "seg_t"), ("x_data", "in", SEG, None)]),
    ("y", [("y_wr", "out", "1", None), ("y_addr", "out", "21", "seg_t"), ("y_data", "out", SEG, None)]),
)


def width_at(w, lge=LGE):
    """A port's width in bits at `lge` from task.json's text ("1", "90", "16*2**LGE"), or None for another form."""
    if w.isdigit():
        return int(w)
    return 16 << lge if w == SEG else None


def fields(name):
    """A struct's fields as the figure writes them: "addr 32, len 24"."""
    return ", ".join(f"{f} {b}" for f, b in STRUCTS[name])


def problems(task_dir):
    """Where the figure disagrees with the task's task.json: its ports (names, directions, widths, types, the order of
    each direction), its package, the memory's constants, the scored parameters and job. [] when it agrees."""
    with open(os.path.join(task_dir, "task.json"), encoding="utf-8") as fh:
        t = json.load(fh)
    bad = []
    drawn = [p for _, rows in GROUPS for p in rows]
    for d, key in (("in", "inputs"), ("out", "outputs")):
        theirs = [(p["name"], d, p["width"], (p.get("type") or "").replace("gemm_pkg::", "") or None)
                  for p in t["ports"][key]]
        mine = [p for p in drawn if p[1] == d]
        if mine != theirs:
            bad.append(f"the {key} drawn are not task.json's: drawn {mine}, task.json {theirs}")
    for name, _, w, typ in drawn:
        if typ is not None and width_at(w) != sum(b for _, b in STRUCTS[typ]):
            bad.append(f"{name}: {typ} drawn {sum(b for _, b in STRUCTS[typ])} bits, the port {w}")
    if t.get("package") != "gemm_pkg.sv":
        bad.append(f"the package is {t.get('package')!r}, the figure draws gemm_pkg.sv's types")
    sc = t.get("scoring") or {}
    for what, mine, theirs in (("scoring.memory", {"tlat_ps": TLAT_PS, "tbeat_ps": TBEAT_PS}, sc.get("memory")),
                               ("scoring.params", {"LGE": LGE}, sc.get("params")), ("scoring.job", JOB, sc.get("job"))):
        if mine != theirs:
            bad.append(f"{what}: drawn {mine}, task.json {theirs}")
    return bad


# the canvas: the environment's column on the left, the module on the right, the score under both
W = 540
LX, LW = 4, 184            # the environment's boxes
MX, MW = 236, 300          # the module
PIN = 17                   # a port's row
INNER = MX + 146           # the module's own text, right of its ports
GAP = 12


def boxes():
    """The environment's four boxes, in GROUPS' order: (head, lines). Every number comes from the model."""
    e = 16 << LGE
    return {
        "env": ("the environment", ["one clock, synchronous reset", f"job: job_t, {sum(b for _, b in STRUCTS['job_t'])}"
                                    " bits:", ", ".join(f"{f} {b}" for f, b in STRUCTS["job_t"][:3]) + ",",
                                    ", ".join(f"{f} {b}" for f, b in STRUCTS["job_t"][3:]),
                                    "the next job after job_done"]),
        "weights": ("weight memory, off chip", ["W: signed 16-bit, in bursts", f"rq: burst_t, {fields('burst_t')}",
                                                f"beat k ≥ {TLAT_PS:,} + {TBEAT_PS:,}·k ps",
                                                "after the request is taken", f"a beat: a segment, {e:,} bits",
                                                "it buffers nothing"]),
        "x": ("activation store", ["X: unsigned 16-bit, the job's", "read only: one segment a", "cycle, any order; the data",
                                   "comes the next cycle", f"x_addr: seg_t, {fields('seg_t')}"]),
        "y": ("result store", ["Y: unsigned 16-bit", "write only: one segment a", "cycle, any order, taken at",
                               "the edge; never read back", f"y_addr: seg_t, {fields('seg_t')}"]),
    }


def task_figure():
    """The task at the scored LGE: the environment's parts left of the module, dashed (given, free), each port an
    arrow in its direction, the module in the accent (what an entry designs, scored), the score under them."""
    e, n, batch = 1 << LGE, 1 << JOB["lgn"], JOB["batch"]
    bx = boxes()
    # the layout: each box as tall as its text or its ports, whichever is more
    tops, y = {}, 56
    for g, rows in GROUPS:
        h = max(16 + 14 * len(bx[g][1]) + 10, PIN * len(rows) + 10)
        tops[g] = (y, h)
        y += h + GAP
    bottom = y - GAP
    h = bottom + 112
    d = Drawing(W, h)
    # the legend
    d.rect(LX, 6, 26, 14, "b-soft")
    d.rect(LX, 6, 26, 14, "e-dash")
    d.text(LX + 34, 17, "given by the task: outside the area, free", "t-note")
    d.rect(LX, 26, 26, 14, "b-hot")
    d.text(LX + 34, 37, "what an entry designs: its area is scored", "t-note")
    d.line(MX + 64, 13, MX + 90, 13, "e-blue")
    d.text(MX + 98, 17, f"a beat or a segment: {16 * e:,} bits", "t-note")
    d.line(MX + 64, 33, MX + 90, 33, "e")
    d.text(MX + 98, 37, "one bit, or a struct", "t-note")
    # the module, under its ports
    d.rect(MX, 50, MW, bottom - 50 + 6, "b-hot")
    d.text(INNER, 74, "gemm #(LGE, LAT)", "t-head")
    d.text(INNER, 90, "what an entry designs,", "t-note")
    d.text(INNER, 104, f"drawn at LGE = {LGE}: E = {e}", "t-note")
    inside = ["All of it is the entry's", "and counts in its area:", "the arrays, the weight", "registers, accumulators,",
              "the output stage, SRAM", "blocks, every pipeline", "register.", "", "Each output: a register.",
              "Requests, reads, writes", "and handshakes may not", "depend on the data.", "", "Y cannot be read back:",
              "every partial sum stays", "inside."]
    for k, line in enumerate(inside):
        if line:
            d.text(INNER, tops["weights"][0] + 14 + 14 * k, line, "t-note")
    # the environment's boxes and the ports between them and the module
    for g, rows in GROUPS:
        y0, bh = tops[g]
        head, lines = bx[g]
        d.rect(LX, y0, LW, bh, "b-soft")
        d.rect(LX, y0, LW, bh, "e-dash")
        d.text(LX + 6, y0 + 16, head, "t-head")
        for k, line in enumerate(lines):
            d.text(LX + 6, y0 + 31 + 14 * k, line, "t-note")
        first = y0 + bh / 2 - PIN * (len(rows) - 1) / 2
        for k, (name, way, w, typ) in enumerate(rows):
            py = first + PIN * k
            cls = "e-blue" if w == SEG else "e"
            if way == "in":
                d.arrow(LX + LW + 2, py, MX - 2, py, cls)
            else:
                d.arrow(MX - 2, py, LX + LW + 2, py, cls)
            d.text(MX + 8, py + 4, name, "t-mono")
            bits = width_at(w)
            note = f"{typ}, {bits} bits" if typ else (f"{bits:,} bits" if bits > 1 else "")
            if note:
                d.text(MX + 8 + 6.6 * len(name) + 8, py + 4, note, "t-note")
    # the score
    y = bottom + 24
    d.line(LX, y - 6, W - 4, y - 6, "w-faint")
    d.text(LX, y + 12, "score = area × cycles × P, in mm²·ms per job; lower is better", "t-head")
    for k, line in enumerate([
            "area: the module's ASAP7 cells and SRAM blocks, composed module by module",
            f"cycles: the scored job, N = {n:,} with a batch of {batch:,}, from one job_done to the next",
            f"P: the slowest module's period, or a slower declared clock; LAT = ⌈{TLAT_PS:,} ps / P⌉",
            "free: the weight memory and its port, the two stores (dashed, not in the area)"]):
        d.text(LX, y + 30 + 15 * k, line, "t-note")
    ports = "; ".join(", ".join(f"{name} ({'in' if way == 'in' else 'out'}"
                                + (f", {typ}, {width_at(w)} bits" if typ else
                                   f", {width_at(w):,} bits" if width_at(w) > 1 else "") + ")"
                                for name, way, w, typ in rows) for _, rows in GROUPS)
    desc = (f"The task gemm drawn at LGE = {LGE}, E = {e} entries a segment of {16 * e:,} bits. On the left, given by "
            "the task and outside the area: the environment, with one clock and a synchronous reset, and the jobs, "
            f"each a job_t ({fields('job_t')}), the next offered after job_done; the weight memory off chip, signed "
            f"16-bit weights read in bursts requested with a burst_t ({fields('burst_t')}), beat k no earlier than "
            f"{TLAT_PS:,} + {TBEAT_PS:,} k ps after the request, each beat {16 * e:,} bits, nothing buffered; the "
            "activation store, read only, one segment a cycle in any order, its data the next cycle; and the result "
            f"store, write only, one segment a cycle, never read back; both addressed by a seg_t ({fields('seg_t')}). "
            f"On the right the one module an entry designs, gemm #(LGE, LAT), with its ports by group: {ports}. "
            "Everything inside it counts in its area. Under them the score: area times cycles times period, in mm²·ms "
            f"per job, at the scored job of N = {n:,} with a batch of {batch:,}.")
    return d, desc


register("gemm-task", task="gemm", designs=[GEMM_PKG], files=("gemm_pkg.sv", "task.json"), check=problems,
         drawn_at=SCORED, scored_at=SCORED, make=lambda: (*task_figure(), round(W * 0.85)), subject="the task")
