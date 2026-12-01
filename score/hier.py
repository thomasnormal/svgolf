#!/usr/bin/env python3.12
"""svGolf COMPOSED score: area and clock period of a design too large to flatten, module by module (ASAP7 view).

A large regular design (tasks of kind `explore-stream`: 16,384 multiply-accumulate cells at the scored size) cannot be
flattened by the pinned WebAssembly Yosys (4 GiB). This file measures every DISTINCT module once and composes:

  flow      stage 1 is canon.ys with one line changed (canon_hier.ys: every module keeps its hierarchy), stage 2 is the
            pinned clocked script svgolf_seq.ys without its `ltp` line (svgolf_seq_hier.ys): the same passes, run on
            every module. A block of the SRAM catalogue (score/sram_asap7.json) stays an instance. Stage 2 runs EACH
            MODULE IN A YOSYS OF ITS OWN (composed_asap7_v3, 2026-12-02): the module's block of stage 1's canonical
            RTLIL, its child modules as black boxes (their ports only), so that a module's netlist is a function of its
            own canonical text and its children's ports. In one process for every module (v1, v2) the names Yosys
            makes come from one counter for the whole run and their order reaches ABC, so the same module text mapped
            differently beside other modules or in another module order (measured 2026-12-01: one cell module at
            1,652, 1,716 and 1,879 ps). The modules run in parallel ($SVGOLF_HIER_JOBS, default JOBS_DEFAULT); the
            order they run in reaches nothing.
  area      every module's OWN cells are weighed by the ASAP7 view (score/ppa.py, `asap7_a0_v1`: each gate one cell,
            repaired by buffering, flip-flops included) with its child instances cut at their pins; the design's area
            is sum(instances x own area) over the modules, plus sum(instances x table area) over the catalogue
            blocks.
  period    max over the modules of each module's own register-to-register period at the scored parameters (the view's
            period of the cut module: paths from its inputs and registers to its registers and outputs): the COMPOSED
            period. A catalogue block's pins are timed with the block's own times (decided 2026-11-30;
            score/sram_asap7.json `timing_sets`, from the pinned Liberty files): a net that carries a block's dataout
            (in the block's module, through outputs that pass it on, into the inputs of the modules that read it)
            starts at the block's clock-to-dataout at the net's load in that module, and a block's input ends with its
            setup. An exploration task scores the effective period, this one or a longer declared one (check.py,
            decided 2026-11-30). `--flat` (a tool, not part of the score) gives the period of a WHOLE design flattened
            at a small point, to compare.
  rule      the composition is meaningful because of the HIERARCHY RULE, checked here on the netlist: in every
            module below the top each output is a register output, a child's output, or a module input passed
            through, and each input of a child instance is driven by a register, a child output, a module input or a
            constant (a catalogue block's inputs are exempt). No combinational path then crosses a module boundary
            inside logic.

What the composed score leaves out, by construction: wires, the clock tree, the delay of nets that fan out across module
boundaries (their buffers are counted as area in the module that drives them; a block's dataout is read at its load
in each module separately), and the clock-to-output time of a register whose path continues in another module. It is
labelled `composed`, never ranked against a flat score.

    python3.12 score/hier.py DESIGN.sv --top gemm --param LGE=7 --param LAT=32 [--json OUT] [--work DIR]
    python3.12 score/hier.py DESIGN.sv --top gemm --param LGE=2 --param LAT=3 --flat     # the flat check-point run
    python3.12 score/hier.py DESIGN.sv --top gemm --param LGE=2 --param LAT=3 --rules    # the hierarchy rule only
    python3.12 score/hier.py DESIGN.sv --top gemm_cell --declare DESIGN.json   # ABC with the declaration's script

ABC runs the pinned script, or an entry's declared one (`--declare` takes the declaration's `abc_script`,
`--abc-script` a script; score/abc_script.py), for every module alike; the flat tool runs the pinned one only.

Exit status 0 weighed (and the rule holds), 1 refused (the rule, an illegal netlist, a failed synthesis), 2 usage.
"""
import argparse
import concurrent.futures
import contextlib
import json
import os
import re
import shutil
import sys
import tempfile
import time
from decimal import Decimal

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

import abc_script  # noqa: E402
import ppa  # noqa: E402
import score  # noqa: E402

VERSION = "composed_asap7_v3"          # v2 (2026-11-30): a catalogue block's pins are timed with its own times;
#                                        v3 (2026-12-02): stage 2 runs every module in a Yosys of its own
JOBS_ENV = "SVGOLF_HIER_JOBS"           # how many modules stage 2 synthesizes at once
JOBS_DEFAULT = 2
CANON_HIER = os.path.join(HERE, "canon_hier.ys")
SEQ_HIER = os.path.join(HERE, "svgolf_seq_hier.ys")
SRAM_TABLE = os.path.join(HERE, "sram_asap7.json")
FLOP = "$_DFF_P_"
PDK = "asap7"


class HierError(Exception):
    """The design cannot be scored (its fault, or the flow's limit); the message says which."""


class RuleError(HierError):
    """The hierarchy rule does not hold; `.findings` lists where."""

    def __init__(self, findings):
        super().__init__("the hierarchy rule does not hold: " + "; ".join(findings[:6])
                         + (f" (and {len(findings) - 6} more)" if len(findings) > 6 else ""))
        self.findings = findings


def sram_table(path=SRAM_TABLE):
    with open(path) as fh:
        t = json.load(fh)
    return {b["name"]: b for b in t["blocks"]}, t


def sram_blackboxes(table):
    out = []
    for b in table.values():
        out.append(f"(* blackbox *)\nmodule {b['name']} (\n  input  logic clk,\n"
                   f"  input  logic [{b['addr_bits'] - 1}:0] ADDRESS,\n  input  logic [{b['width'] - 1}:0] wd,\n"
                   "  input  logic banksel, read, write,\n"
                   f"  output logic [{b['width'] - 1}:0] dataout\n);\nendmodule\n")
    return "\n".join(out)


SRAM_IN = ("clk", "ADDRESS", "wd", "banksel", "read", "write")
SRAM_OUT = ("dataout",)


# --------------------------------------------------------------------------------------------------- synthesis
# a module name of the canonical RTLIL goes into a Yosys script (`-top`): no whitespace, nothing Yosys's script
# reader treats as a separator or a comment, nothing the templates use
_SAFE_NAME = re.compile(r"[^\s;#\"@`]+")


def split_rtlil(text):
    """{module name: its block of the RTLIL text, the attribute lines before it included}, in file order."""
    mods, pre, cur, name = {}, [], None, None
    for ln in text.split("\n"):
        if cur is None:
            if ln.startswith("attribute "):
                pre.append(ln)
            elif ln.startswith("module "):
                name, cur, pre = ln.split()[1], pre + [ln], []
            else:
                pre = []
        else:
            cur.append(ln)
            if ln == "end":
                mods[name] = "\n".join(cur) + "\n"
                cur = None
    if cur is not None:
        raise HierError(f"the canonical RTLIL ends inside module {name}")
    return mods


def is_blackbox(block):
    return re.search(r"^attribute \\blackbox 1$", block, re.M) is not None


def port_stub(block):
    """A module as a black box: its header and its port wires, nothing else."""
    lines = block.split("\n")
    head = next(ln for ln in lines if ln.startswith("module "))
    ports = [ln for ln in lines if ln.startswith("  wire ") and re.search(r" (input|output|inout) \d+ ", ln)]
    return "attribute \\blackbox 1\n" + head + "\n" + "".join(p + "\n" for p in ports) + "end\n"


def module_texts(il_text):
    """[(module name, the RTLIL text stage 2 synthesizes it from)] for every module of the canonical RTLIL that is
    not a black box, by name: the module's own block, after the blocks of the child modules it instantiates as black
    boxes (a module of the design: its ports only; a catalogue block: its block as stage 1 wrote it), by name."""
    mods = split_rtlil(il_text)
    out = []
    for name in sorted(mods):
        block = mods[name]
        if is_blackbox(block):
            continue
        if not _SAFE_NAME.fullmatch(name):
            raise HierError(f"module name {name!r}: a name with whitespace or one of ; # \" @ ` cannot be scored")
        kids = sorted(set(re.findall(r"^  cell (\S+) ", block, re.M)) & set(mods))
        out.append((name, "".join(mods[k] if is_blackbox(mods[k]) else port_stub(mods[k]) for k in kids) + block))
    return out


def verilog_module(text, name):
    """The text of module `name` in a netlist `write_verilog` wrote."""
    for m in re.finditer(r"^module\s+(\\\S+|[^\s(]+)\s*\(.*?^endmodule\n?", text, re.M | re.S):
        if m.group(1).lstrip("\\") == name.lstrip("\\"):
            return m.group(0)
    raise HierError(f"the netlist of module {show(name.lstrip(chr(92)))} has no module of that name")


def hier_jobs(jobs=None):
    """How many modules stage 2 synthesizes at once: `jobs`, else $SVGOLF_HIER_JOBS, else JOBS_DEFAULT (at least 1)."""
    if jobs is None:
        try:
            jobs = int(os.environ.get(JOBS_ENV) or JOBS_DEFAULT)
        except ValueError:
            jobs = JOBS_DEFAULT
    return max(1, int(jobs))


def _memory_error(said, where):
    return ("bad_alloc" in said or "unreachable" in said), (
        "the pinned flow ran out of the rating build's memory (4 GiB)" + where)


def abc_fill(script):
    """svgolf_seq_hier.ys's @ABCSCRIPT@: empty for the pinned script (`script` None), else ` -script +...`, the
    declared script with the fixed mapping tail (score/abc_script.py; raises HierError when it is refused)."""
    if script is None:
        return ""
    try:
        return " -script " + abc_script.yosys_argument(script)
    except abc_script.ScriptError as e:
        raise HierError(str(e))


def synth_module(yosys, name, text, d, script=None):
    """Stage 2 on one module in a Yosys of its own: `text` (module_texts) in `d`, ABC with the declared `script`
    (None: the pinned one). Returns (its netlist's text, the seconds it took); raises HierError."""
    os.makedirs(d, exist_ok=True)
    il, stat, netlist = (os.path.join(d, f) for f in ("module.il", "stat.json", "netlist.v"))
    with open(il, "w") as fh:
        fh.write(text)
    script = score.fill_template(SEQ_HIER, {"@RTLIL@": f'"{il}"', "@TOP@": name, "@STAT@": f'"{stat}"',
                                            "@NETLIST@": f'"{netlist}"', "@ABCSCRIPT@": abc_fill(script)})
    t0 = time.time()
    shown = show(name.lstrip("\\"))
    try:
        score.run_yosys(yosys, script, d, "synth")
    except score.ScoreError as e:
        said = str(e)
        oom, words = _memory_error(said, f" on module {shown}")
        if oom:
            raise HierError(words + ": a module's own logic is synthesized whole, so split a large module into "
                            "smaller ones (and avoid run-time indexing of wide vectors)")
        raise HierError(f"the pinned flow failed on module {shown}: {said[-1500:]}")
    with open(os.path.join(d, "synth.log"), errors="replace") as fh:
        removals = score.flop_removals(fh.read())
    bad = [ln for k in ("undefined", "constant_one_or_x", "memory_undefined", "fsm_mapped") for ln in removals.get(k) or []]
    if bad:
        raise HierError(f"module {shown}: never-loaded register or memory: the pinned flow removes a flip-flop while "
                        f"reads of it remain (its log: `{bad[0]}`" + (f" and {len(bad) - 1} more" if len(bad) > 1
                                                                       else "")
                        + "); reset it, load it with a value other than its own, or remove it (the rule of every "
                        "clocked task)")
    with open(netlist) as fh:
        return verilog_module(fh.read(), name), round(time.time() - t0, 1)


def synthesize(sources, top, params, work, flat=False, yosys=None, jobs=None, progress=None, script=None):
    """The two-stage flow with the SRAM black boxes: the netlist path and the run's facts. `flat`: canon.ys (the
    whole design flattened: a check-point run) and svgolf_seq.ys, with the pinned ABC script; else canon_hier.ys
    (every module kept) and stage 2 on every module in a Yosys of its own (module_texts, synth_module; `jobs` at once,
    hier_jobs), each with the declared ABC `script` (None: the pinned one), the netlist the modules' netlists one
    after the other, by name."""
    if script is not None and flat:
        raise HierError("the flat check-point run (--flat, a tool) runs the pinned ABC script only")
    abc_fill(script)                                  # a refused script stops here, before anything runs
    canon_script = None if script is None else abc_script.canonical(script)
    yosys = score.yosys_bin(yosys)
    table, _ = sram_table()
    os.makedirs(work, exist_ok=True)
    lib = os.path.join(work, "sram_blackbox.sv")
    with open(lib, "w") as fh:
        fh.write(sram_blackboxes(table))
    read, _ = score.gate_sources(list(sources), work)
    il, netlist = os.path.join(work, "canon.il"), os.path.join(work, "netlist.v")
    stat, ltp = os.path.join(work, "stat.json"), os.path.join(work, "ltp.txt")
    canon = score.CANON_SCRIPT if flat else CANON_HIER
    seq = score.FLOWS["seq"][0] if flat else SEQ_HIER
    t0 = time.time()
    try:
        score.run_yosys(yosys, score.render_canon(read + [lib], top, params, il, canon), work, "canon", read + [lib])
        if flat:
            score.run_yosys(yosys, score.render_script(il, top, stat, ltp, netlist, seq), work, "synth")
    except score.ScoreError as e:
        said = str(e)
        oom, words = _memory_error(said, " flattening the design at this point" if flat else " in stage 1")
        if oom:
            raise HierError(words)
        raise HierError(f"the pinned flow failed{'' if flat else ' with the hierarchy kept'}: {said[-1500:]}")
    facts = {"yosys_version": score.yosys_version(yosys), "rating_build": score.is_rating_build(yosys),
             "canon_script_sha256": score.sha256_file(canon), "script_sha256": score.sha256_file(seq),
             "rtlil_sha256": score.sha256_file(il), "abc_script": canon_script,
             "abc_script_sha256": None if script is None else abc_script.sha256(script)}
    if flat:
        with open(os.path.join(work, "synth.log"), errors="replace") as fh:
            removals = score.flop_removals(fh.read())
        bad = [ln for k in ("undefined", "constant_one_or_x", "memory_undefined", "fsm_mapped")
               for ln in removals.get(k) or []]
        if bad:
            raise HierError("never-loaded register or memory: the pinned flow removes a flip-flop while reads of it "
                            f"remain (its log: `{bad[0]}`" + (f" and {len(bad) - 1} more" if len(bad) > 1 else "")
                            + "); reset it, load it with a value other than its own, or remove it (the rule of every "
                            "clocked task)")
        return netlist, dict(facts, netlist_sha256=score.sha256_file(netlist), seconds=round(time.time() - t0, 1))
    with open(il) as fh:
        todo = module_texts(fh.read())
    n = hier_jobs(jobs)
    # the largest first, so that the last to finish is a small one; where each runs is its index by name
    order = sorted(range(len(todo)), key=lambda k: (-len(todo[k][1]), k))
    results, seconds = {}, {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=n) as pool:
        futs = {pool.submit(synth_module, yosys, todo[k][0], todo[k][1], os.path.join(work, f"m{k:03d}"), script): k
                for k in order}
        failed = None
        for f in concurrent.futures.as_completed(futs):
            k = futs[f]
            try:
                results[k], seconds[show(todo[k][0].lstrip("\\"))] = f.result()
            except HierError as e:
                if failed is None or k < failed[0]:
                    failed = (k, e)
                for g in futs:
                    g.cancel()
                continue
            if progress:
                name = show(todo[k][0].lstrip("\\"))
                progress(f"hier: synthesized {name} [{seconds[name]} s]")
    if failed is not None:
        raise failed[1]
    with open(netlist, "w") as fh:
        fh.write("\n".join(results[k] for k in range(len(todo))))
    return netlist, dict(facts, netlist_sha256=score.sha256_file(netlist), jobs=n, module_seconds=seconds,
                         seconds=round(time.time() - t0, 1))


# ------------------------------------------------------------------------------------------- reading the netlist
_MOD_RE = re.compile(r"^module\s+(\\\S+|[^\s(]+)\s*\(([^;]*)\);\n(.*?)^endmodule", re.M | re.S)
_DECL_RE = re.compile(r"^\s*(input|output|inout|wire)\s*(?:\[(\d+):(\d+)\])?\s*(\\\S+|[^\s;]+)\s*;", re.M)
_CELL_RE = re.compile(r"^\s*(\\\S+|[^\s(;=]+)\s+(\\\S+|[^\s(;=]+)\s*\(\s*((?:\.[\w$]+\s*\([^)]*\)\s*,?\s*)*)\)\s*;", re.M)
_PIN_RE = re.compile(r"\.([\w$]+)\s*\(([^)]*)\)")
_ASSIGN_RE = re.compile(r"^\s*assign\s+(.+?)\s*=\s*(.+?);", re.M | re.S)
_KEYWORDS = {"module", "input", "output", "inout", "wire", "reg", "assign", "endmodule"}


class Module:
    def __init__(self, name):
        self.name = name
        self.ports = []            # (name, direction, width), in declaration order
        self.widths = {}           # vector -> (hi, lo)
        self.gates = []            # (kind, instance, {pin: bit})
        self.children = []         # (type, instance, {pin: [bits, MSB first]})
        self.alias = {}            # bit -> bit
        self.gate_text = []        # the text of the gate instances and assigns, as Yosys wrote them
        self.decl_text = []

    def resolve(self, bit):
        n = 0
        while bit in self.alias:
            bit = self.alias[bit]
            n += 1
            if n > 1000000:
                raise HierError(f"netlist: alias loop in {self.name}")
        return bit


def read_netlist(text):
    """The modules of a hierarchical netlist `write_verilog -noattr -noexpr` wrote: {name: Module}."""
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
    mods = {}
    for m in _MOD_RE.finditer(text):
        name, body = m.group(1).lstrip("\\"), m.group(3)
        mod = Module(name)
        for d in _DECL_RE.finditer(body):
            kind, hi, lo, n = d.groups()
            if kind == "inout":
                raise HierError(f"netlist: inout port {n} in {name}")
            if hi is not None:
                mod.widths.setdefault(n, (int(hi), int(lo)))
            if kind != "wire":
                mod.ports.append((n, kind, 1 if hi is None else int(hi) - int(lo) + 1))
        for a in _ASSIGN_RE.finditer(body):
            lhs, rhs = ppa._bits(a.group(1), mod.widths), ppa._bits(a.group(2), mod.widths, xok=True)
            if len(lhs) != len(rhs):
                raise HierError(f"netlist: assign width mismatch in {name}: {a.group(0)[:80]!r}")
            for l, r in zip(lhs, rhs):
                mod.alias[l] = r
            mod.gate_text.append(a.group(0))
        ncell = 0
        for c in _CELL_RE.finditer(body):
            kind, inst = c.group(1).lstrip("\\"), c.group(2)
            if kind in _KEYWORDS:
                continue
            ncell += 1
            pins = {p.group(1): ppa._bits(p.group(2), mod.widths) if p.group(2).strip() else []
                    for p in _PIN_RE.finditer(c.group(3))}
            if re.fullmatch(r"\$_\w+_", kind):
                bad = [p for p, b in pins.items() if len(b) != 1]
                if bad:
                    raise HierError(f"netlist: gate pin {bad[0]} of {kind} in {name} is not one bit")
                mod.gates.append((kind, inst, {p: b[0] for p, b in pins.items()}))
                mod.gate_text.append(c.group(0))
            else:
                mod.children.append((kind, inst, pins))
        opened = len(re.findall(r"^\s*(?!module\b|input\b|output\b|inout\b|wire\b|reg\b|assign\b)(?:\\\S+|[^\s(;=]+)"
                                r"\s+(?:\\\S+|[^\s(;=]+)\s*\(", body, re.M))
        if opened != ncell:
            raise HierError(f"netlist: some instances of {name} could not be read ({opened} opened, {ncell} read)")
        mods[name] = mod
    if not mods:
        raise HierError("netlist: no module found")
    return mods


def pin_dirs(mods, table, kind):
    """{pin: 'input' | 'output'} of a child type: a module of the netlist, or a catalogue block."""
    if kind in table:
        return {**dict.fromkeys(SRAM_IN, "input"), **dict.fromkeys(SRAM_OUT, "output")}
    if kind not in mods:
        raise HierError(f"netlist: instance of `{kind}`, which is neither a module of the design nor a block of the "
                        "SRAM catalogue (score/sram_asap7.json)")
    return {n: d for n, d, _ in mods[kind].ports}


def clock_ports(mods, table):
    """{module: set of input ports that are clocks}: an input every use of which is a flip-flop's clock pin or a
    child's clock port. Computed bottom-up (a module's children first)."""
    out, order = {}, topo_order(mods, table)
    for name in order:
        mod = mods[name]
        use = {}                                     # resolved bit -> True while every use is a clock use
        for kind, _, pins in mod.gates:
            for p, b in pins.items():
                if p in ("Y", "Q"):
                    continue
                r = mod.resolve(b)
                use[r] = use.get(r, True) and (kind == FLOP and p == "C")
        for kind, _, pins in mod.children:
            dirs = pin_dirs(mods, table, kind)
            cks = {"clk"} if kind in table else out[kind]
            for p, bits in pins.items():
                if dirs.get(p) != "input":
                    continue
                for b in bits:
                    r = mod.resolve(b)
                    use[r] = use.get(r, True) and (p in cks)
        outs = {mod.resolve(b) for n, d, _ in mod.ports if d == "output" for b in ppa._bits(n, mod.widths)}
        out[name] = {n for n, d, w in mod.ports
                     if d == "input" and w == 1 and use.get(n) is True and n not in outs}
    return out


def topo_order(mods, table):
    """The modules, children before parents."""
    seen, order = set(), []

    def visit(n, stack=()):
        if n in seen:
            return
        if n in stack:
            raise HierError(f"netlist: recursive instantiation of {n}")
        for kind, _, _ in mods[n].children:
            if kind in mods:
                visit(kind, stack + (n,))
            elif kind not in table:
                pin_dirs(mods, table, kind)          # raises: an unknown cell
        seen.add(n)
        order.append(n)
    for n in mods:
        visit(n)
    return order


def instance_counts(mods, table, top):
    """How many instances of every module and catalogue block the design has."""
    counts = {n: 0 for n in mods}
    blocks = {}
    counts[top] = 1
    for name in reversed(topo_order(mods, table)):   # parents before children
        if not counts[name]:
            continue
        for kind, _, _ in mods[name].children:
            if kind in table:
                blocks[kind] = blocks.get(kind, 0) + counts[name]
            else:
                counts[kind] += counts[name]
    return counts, blocks


def drivers(mod, mods, table, clocks):
    """{resolved bit: 'reg' | 'logic' | 'child' | 'input'} for every driven bit of `mod`."""
    drv = {}
    for kind, _, pins in mod.gates:
        out = pins.get("Q" if kind == FLOP else "Y")
        if out is not None:
            drv[out] = "reg" if kind == FLOP else "logic"
    for kind, _, pins in mod.children:
        dirs = pin_dirs(mods, table, kind)
        for p, bits in pins.items():
            if dirs.get(p) == "output":
                for b in bits:
                    drv[b] = "child"
    for n, d, _ in mod.ports:
        if d == "input":
            for b in ppa._bits(n, mod.widths):
                drv[b] = "input"
    return drv


def rule_findings(mods, table, top, clocks=None):
    """Where the hierarchy rule fails, in words ([]: it holds)."""
    clocks = clocks or clock_ports(mods, table)
    bad = []
    for name in sorted(mods):
        mod = mods[name]
        drv = drivers(mod, mods, table, clocks)
        if name != top:
            for n, d, _ in mod.ports:
                if d != "output":
                    continue
                hits = [b for b in ppa._bits(n, mod.widths) if drv.get(mod.resolve(b)) == "logic"]
                if hits:
                    bad.append(f"module {show(name)}: output `{n}` is driven by logic ({len(hits)} bit"
                               f"{'s' if len(hits) > 1 else ''}, e.g. {hits[0]}); an output of a module below the top is "
                               "a register output, a child's output or a module input")
        for kind, inst, pins in mod.children:
            if kind in table:
                continue                              # a catalogue block's inputs may be driven by logic
            dirs = pin_dirs(mods, table, kind)
            for p, bits in sorted(pins.items()):
                if dirs.get(p) != "input":
                    continue
                hits = [b for b in bits if drv.get(mod.resolve(b)) == "logic"]
                if hits:
                    bad.append(f"module {show(name)}: input `{p}` of its instance of {show(kind)} is driven by logic "
                               f"({len(hits)} bit{'s' if len(hits) > 1 else ''}); a child's input is driven by a "
                               "register, a child output, a module input or a constant")
    return bad


def show(name):
    """A module's name as the design wrote it (`$paramod\\gemm_row\\LGE=...` -> gemm_row)."""
    m = re.match(r"\$paramod(?:\$[0-9a-f]+)?\\([^\\]+)", name)
    return m.group(1) if m else name


def cut_text(mod, mods, table, clocks):
    """`mod`'s own cells as one flat netlist the ASAP7 view reads: its gates and assigns as they are, every child
    instance replaced by ports at its pins (a child's output becomes an input of the cut module, a child's input an
    output, bit by bit; clock pins and constant bits make no port)."""
    ports, decls, assigns, k = [], [], [], 0
    for n, d, w in mod.ports:
        ports.append(n)
    body_decls = []
    for n, d, w in mod.ports:
        rng = f"[{mod.widths[n][0]}:{mod.widths[n][1]}] " if n in mod.widths else ""
        body_decls.append(f"  {d} {rng}{n} ;")
    wires = []
    for n, (hi, lo) in mod.widths.items():
        if n not in {p[0] for p in mod.ports}:
            wires.append(f"  wire [{hi}:{lo}] {n} ;")
    for kind, inst, pins in mod.children:
        dirs = pin_dirs(mods, table, kind)
        cks = {"clk"} if kind in table else clocks[kind]
        for p, bits in sorted(pins.items()):
            if p in cks or p not in dirs:
                continue
            for b in bits:
                if b in ("0", "1", ppa.XBIT):
                    continue
                name = f"hcut{k}"
                k += 1
                ports.append(name)
                if dirs[p] == "output":
                    decls.append(f"  input {name} ;")
                    assigns.append(f"  assign {b} = {name};")
                else:
                    decls.append(f"  output {name} ;")
                    assigns.append(f"  assign {name} = {b};")
    return ("module cut (" + ", ".join(ports) + ");\n" + "\n".join(body_decls + wires + decls) + "\n"
            + "\n".join(g.strip("\n") for g in mod.gate_text) + "\n" + "\n".join(assigns) + "\nendmodule\n")


# ------------------------------------------------------------------------------- the catalogue blocks' own timing
def _view_table(t, transpose=False):
    """A table of sram_asap7.json `timing_sets` as the view's Table (index_1 the clock's transition in ns; index_2 the
    load in pF, or the constrained input's transition when `transpose` turns a setup table round)."""
    tb = object.__new__(ppa.Table)
    tb.i1 = [float(x) for x in t["index_1"].split(",")]
    tb.i2 = [float(x) for x in t["index_2"].split(",")]
    tb.v = [[float(x) for x in row.split(",")] for row in t["values"]]
    if transpose:
        tb.i1, tb.i2 = tb.i2, tb.i1
        tb.v = [list(col) for col in zip(*tb.v)]
    return tb


class BlockTiming:
    """One catalogue block's timing: the clock-to-dataout tables and its inputs' setup tables (score/sram_asap7.json,
    read from the pinned Liberty files by score/sram_asap7_timing.py)."""

    def __init__(self, name, tm):
        self.name = name
        cq = tm["clk_to_dataout"]
        if cq["cell_rise"]["variables"] != ["input_net_transition", "total_output_net_capacitance"]:
            raise HierError(f"sram_asap7.json: {name}: the clock-to-dataout tables are not over (clock transition, load)")
        self.cq = {k: _view_table(cq[k]) for k in ("cell_rise", "cell_fall", "rise_transition", "fall_transition")}
        self.setup = {}
        for pin, tabs in tm["setup"].items():
            for k, t in tabs.items():
                if t["variables"] != ["constrained_pin_transition", "related_pin_transition"]:
                    raise HierError(f"sram_asap7.json: {name} {pin} {k}: not over (the input's, the clock's transition)")
                self.setup.setdefault(pin, {})[k] = _view_table(t, transpose=True)

    def start(self, design, net, slew, po, audit):
        """{edge: (arrival, transition)} of a dataout net at its load in `design`, the clock edge at 0."""
        where = ("block dataout", net, self.name)
        return {e: (ppa._read(self.cq["cell_" + w], slew, design.load_edge_pf(net, po, e), audit, where),
                    ppa._read(self.cq[w + "_transition"], slew, design.load_edge_pf(net, po, e), audit, where))
                for e, w in (("r", "rise"), ("f", "fall"))}

    def setup_fn(self, pin, slew, audit, net):
        """setup(edge, transition) of input `pin` driven by `net`, in ns (0 for an edge the file states no constraint
        for). A transition past the table is the driving net's, as at a flop's D (the view's repair buffers it)."""
        tabs = self.setup.get(pin, {})

        def setup(e, tr):
            t = tabs.get("rise_constraint" if e == "r" else "fall_constraint")
            return 0.0 if t is None else ppa._read(t, slew, tr, audit, ("D", net, f"{self.name} {pin}"))
        return setup


def block_timings(full):
    """{block name: BlockTiming} of the catalogue table `full` (sram_asap7.json as read): every block must have one."""
    sets = full.get("timing_sets") or {}
    missing = [b["name"] for b in full["blocks"] if b.get("timing") not in sets]
    if missing:
        raise HierError(f"sram_asap7.json: no timing for {missing[0]} (and {len(missing) - 1} more)")
    return {b["name"]: BlockTiming(b["name"], sets[b["timing"]]) for b in full["blocks"]}


def block_reads(mods, table, order):
    """Where a catalogue block's dataout arrives: ({(module, input bit): block}, {(module, output bit): block}), the
    nets that carry a block's dataout through pass-through outputs into a parent and into the inputs of the modules
    that read them, to a fixed point."""
    late_in, late_out = {}, {}

    def bits(name, port):
        return ppa._bits(port, mods[name].widths)

    def carried(name):
        mod, out = mods[name], {}
        for n, d, _ in mod.ports:
            if d == "input":
                for b in bits(name, n):
                    if (name, b) in late_in:
                        out[mod.resolve(b)] = late_in[(name, b)]
        for kind, _, pins in mod.children:
            if kind in table:
                for b in pins.get("dataout", []):
                    out[mod.resolve(b)] = kind
                continue
            ports = {x for x, _, _ in mods[kind].ports}
            for p, bs in pins.items():
                cb = bits(kind, p) if p in ports else []
                for i, b in enumerate(bs):
                    if i < len(cb) and (kind, cb[i]) in late_out:
                        out[mod.resolve(b)] = late_out[(kind, cb[i])]
        return out

    for _ in range(len(order) + 1):
        before = (len(late_in), len(late_out))
        for name in order:                               # children first: what each module passes out
            mod, c = mods[name], carried(name)
            for n, d, _ in mod.ports:
                if d == "output":
                    for b in bits(name, n):
                        if mod.resolve(b) in c:
                            late_out[(name, b)] = c[mod.resolve(b)]
        for name in reversed(order):                     # parents first: what each child receives
            mod, c = mods[name], carried(name)
            for kind, _, pins in mod.children:
                if kind in table:
                    continue
                dirs = pin_dirs(mods, table, kind)
                for p, bs in pins.items():
                    if dirs.get(p) != "input":
                        continue
                    cb = bits(kind, p)
                    for i, b in enumerate(bs):
                        if i < len(cb) and mod.resolve(b) in c:
                            late_in[(kind, cb[i])] = c[mod.resolve(b)]
        if (len(late_in), len(late_out)) == before:
            break
    return late_in, late_out


def cut_block_pins(mod, name, mods, table, clocks, late_in, late_out):
    """The cut module's ports that a catalogue block times (cut_text's names): ({input port: block}, {output port:
    (block, its input pin)})."""
    starts, ends, k = {}, {}, 0
    for n, d, _ in mod.ports:
        if d == "input":
            for b in ppa._bits(n, mod.widths):
                if (name, b) in late_in:
                    starts[b] = late_in[(name, b)]
    for kind, inst, pins in mod.children:
        dirs = pin_dirs(mods, table, kind)
        cks = {"clk"} if kind in table else clocks[kind]
        ports = None if kind in table else {x for x, _, _ in mods[kind].ports}
        for p, bits in sorted(pins.items()):
            if p in cks or p not in dirs:
                continue
            cb = None if kind in table or p not in ports else ppa._bits(p, mods[kind].widths)
            for i, b in enumerate(bits):
                if b in ("0", "1", ppa.XBIT):
                    continue
                port = f"hcut{k}"
                k += 1
                if dirs[p] == "output":
                    if kind in table:
                        starts[port] = kind
                    elif cb and i < len(cb) and (kind, cb[i]) in late_out:
                        starts[port] = late_out[(kind, cb[i])]
                elif kind in table:
                    ends[port] = (kind, p)
    return starts, ends


@contextlib.contextmanager
def timed_blocks(starts, ends, timings):
    """Within the block, the view's STA (ppa.Design.sta) starts every cut input in `starts` at its block's
    clock-to-dataout (at the net's load in the module, the clock's transition the view's) and ends every cut output in
    `ends` with the block input's setup. Nothing else of the view changes."""
    if not starts and not ends:
        yield
        return
    orig = ppa.Design.sta

    def sta(self, pi_slew_ns, po_load_pf, st=None, en=(), drive=None, audit=None):
        st = dict(st or {})
        for n in self.nl.pi:
            if n in starts:
                st[n] = timings[starts[n]].start(self, n, pi_slew_ns, po_load_pf, audit)
        en = list(en)
        for port, bit, net in self.nl.po:
            hit = ends.get(self.nl.port_bit(port, bit)) or ends.get(port)
            if hit:
                r = self.nl.resolve(net)
                en.append((r, timings[hit[0]].setup_fn(hit[1], pi_slew_ns, audit, r)))
        return orig(self, pi_slew_ns, po_load_pf, st, en, drive, audit)
    ppa.Design.sta = sta
    try:
        yield
    finally:
        ppa.Design.sta = orig


# ---------------------------------------------------------------------------------------------------- weighing
def open_asap7():
    pins = ppa.Pins(ppa.pdk_paths(PDK)[0])
    return ppa.Liberty(ppa.find_liberty(None, pins), pins), pins


def weigh_module(mod, mods, table, clocks, lib, pins, blocks=None):
    """The own cells of one module on the ASAP7 view: area (1e-5 um^2), period (ps), cells, flops. A module without
    a cell of its own (wiring only) weighs nothing unless its nets need buffers. `blocks`: (starts, ends, timings) of
    the catalogue blocks' pins in this module (cut_block_pins, block_timings), timed with the blocks' own times."""
    text = cut_text(mod, mods, table, clocks)
    if not mod.gates:
        return {"area_e5um2": 0, "period_ps": 0, "cells": 0, "flops": 0, "gates": 0, "wiring_only": True}
    starts, ends, timings = blocks or ({}, {}, {})
    try:
        with timed_blocks(starts, ends, timings):
            a = ppa.analyze(text, lib, pins)
    except ppa.IllegalNetlist as e:
        raise HierError(f"module {show(mod.name)}: {' '.join(str(e).split())}")
    except ppa.PpaError as e:
        raise HierError(f"module {show(mod.name)}: the ASAP7 view cannot weigh it: {' '.join(str(e).split())}")
    return {"area_e5um2": a.area_e4, "period_ps": round(a.t_ns * 1000), "cells": a.cells, "flops": a.flops or 0,
            "gates": a.scored_gates, "critical": {"output": a.crit_output, "cells": a.crit_cells},
            "block_pins": {"starts": len(starts), "ends": len(ends)}}


def area_e5(text):
    return int((Decimal(str(text)) * 100000).to_integral_exact())


def compose(netlist_text, top, lib=None, pins=None, check_rule=True, progress=None):
    """The composed columns of a hierarchical netlist: per module and in total. Raises RuleError / HierError."""
    table, full = sram_table()
    timings = block_timings(full)
    mods = read_netlist(netlist_text)
    if top not in mods:
        raise HierError(f"netlist: no module `{top}`")
    clocks = clock_ports(mods, table)
    late_in, late_out = block_reads(mods, table, topo_order(mods, table))
    if check_rule:
        bad = rule_findings(mods, table, top, clocks)
        if bad:
            raise RuleError(bad)
    if lib is None:
        lib, pins = open_asap7()
    counts, blocks = instance_counts(mods, table, top)
    rows, area, cells, flops, period, slowest = [], 0, 0, 0, 0, None
    for name in sorted(mods, key=lambda n: (show(n), n)):
        if not counts[name]:
            continue
        t0 = time.time()
        pins_timed = (*cut_block_pins(mods[name], name, mods, table, clocks, late_in, late_out), timings)
        w = weigh_module(mods[name], mods, table, clocks, lib, pins, pins_timed)
        if progress:
            progress(f"hier: {show(name)}: {w['cells']} cells, {w['period_ps']} ps [{time.time() - t0:.1f} s]")
        rows.append({"module": show(name), "name": name, "instances": counts[name], **w})
        area += counts[name] * w["area_e5um2"]
        cells += counts[name] * w["cells"]
        flops += counts[name] * w["flops"]
        if w["period_ps"] > period:
            period, slowest = w["period_ps"], show(name)
    sram_rows, sram_area, sram_bits = [], 0, 0
    for kind in sorted(blocks):
        b = table[kind]
        sram_rows.append({"block": kind, "instances": blocks[kind], "area_e5um2": area_e5(b["area_um2"]),
                          "words": b["words"], "width": b["width"]})
        sram_area += blocks[kind] * area_e5(b["area_um2"])
        sram_bits += blocks[kind] * b["words"] * b["width"]
    return {"version": VERSION, "pdk": PDK, "ppa_version": pins.version, "ppa_pins_sha256": pins.sha256,
            "liberty_sha256": lib.sha256, "sram_table_sha256": score.sha256_file(SRAM_TABLE),
            "area_e5um2": area + sram_area, "area_um2": (area + sram_area) / 100000,
            "cells_area_e5um2": area, "sram_area_e5um2": sram_area, "sram_bits": sram_bits,
            "cells": cells, "flops": flops, "module_period_ps": period, "slowest_module": slowest,
            "modules": rows, "sram": sram_rows}


def flat_period(netlist_text, top, lib=None, pins=None):
    """The period of a FLAT netlist (the whole design at a small point), catalogue blocks cut at their pins."""
    table, full = sram_table()
    mods = read_netlist(netlist_text)
    if list(mods) != [top]:
        raise HierError(f"netlist: expected the one flat module `{top}`, found {sorted(mods)}")
    if lib is None:
        lib, pins = open_asap7()
    clocks = clock_ports(mods, table)
    blocks = (*cut_block_pins(mods[top], top, mods, table, clocks, {}, {}), block_timings(full))
    w = weigh_module(mods[top], mods, table, clocks, lib, pins, blocks)
    return {"period_ps": w["period_ps"], "cells": w["cells"], "flops": w["flops"], "critical": w.get("critical")}


def score_design(sources, top, params, work, check_rule=True, progress=None, jobs=None, script=None):
    """Synthesize with the hierarchy kept at `params` (ABC with the declared `script`, None: the pinned one) and
    compose. Returns the columns with the flow's facts."""
    netlist, facts = synthesize(sources, top, params, work, progress=progress, jobs=jobs, script=script)
    if progress:
        progress(f"hier: synthesized at {params} [{facts['seconds']} s]")
    with open(netlist) as fh:
        cols = compose(fh.read(), top, check_rule=check_rule, progress=progress)
    cols.update(params=dict(params), flow=facts, hier_script_sha256=score.sha256_file(os.path.abspath(__file__)))
    return cols


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("sources", nargs="+")
    ap.add_argument("--top", required=True)
    ap.add_argument("--param", action="append")
    ap.add_argument("--flat", action="store_true", help="flatten (a small point): the flat period")
    ap.add_argument("--rules", action="store_true", help="the hierarchy rule only (no weighing)")
    ap.add_argument("--work")
    ap.add_argument("--json")
    ap.add_argument("--jobs", type=int, help=f"modules synthesized at once (default ${JOBS_ENV}, else {JOBS_DEFAULT})")
    ap.add_argument("--abc-script", help="ABC with this script (score/abc_script.py), not the pinned one")
    ap.add_argument("--declare", help="an entry's declaration: ABC with its `abc_script`, if it has one")
    args = ap.parse_args(argv)
    script = args.abc_script
    if args.declare:
        if script is not None:
            ap.error("--abc-script or --declare, not both")
        with open(args.declare) as fh:
            script = (json.load(fh) or {}).get("abc_script")
    if script is not None:
        ok, why = abc_script.check(script)
        if why:
            print(json.dumps({"error": why}, indent=2))
            return 1
    params = score.parse_params(args.param)
    work = os.path.abspath(args.work) if args.work else tempfile.mkdtemp(prefix="svgolf-hier-")
    say = lambda s: print(s, file=sys.stderr, flush=True)       # noqa: E731
    try:
        if args.flat:
            netlist, facts = synthesize(args.sources, args.top, params, work, flat=True, script=script)
            with open(netlist) as fh:
                res = {"flat": flat_period(fh.read(), args.top), "params": params, "flow": facts}
        elif args.rules:
            netlist, facts = synthesize(args.sources, args.top, params, work, jobs=args.jobs, script=script)
            table, _ = sram_table()
            with open(netlist) as fh:
                mods = read_netlist(fh.read())
            bad = rule_findings(mods, table, args.top)
            res = {"rule": "holds" if not bad else "fails", "findings": bad, "params": params,
                   "modules": sorted({show(n) for n in mods})}
            if bad:
                print(json.dumps(res, indent=2))
                return 1
        else:
            res = score_design(args.sources, args.top, params, work, progress=say, jobs=args.jobs, script=script)
    except HierError as e:
        print(json.dumps({"error": str(e), **({"findings": e.findings} if isinstance(e, RuleError) else {})}, indent=2))
        return 1
    finally:
        if not args.work:
            shutil.rmtree(work, ignore_errors=True)
    text = json.dumps(res, indent=2, sort_keys=True)
    print(text)
    if args.json:
        with open(args.json, "w") as fh:
            fh.write(text + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
