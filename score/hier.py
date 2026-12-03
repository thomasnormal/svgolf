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
            order they run in reaches nothing. A scored run then checks every module's netlist EQUIVALENT to the
            module before the ABC script, flip-flops and child instances cut (`equivalence`, 2026-12-02).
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
import hashlib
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
# the wall clock one module's Yosys run in stage 2 may take, and each step of its equivalence check: three times the
# flow's 1,800 s (score.YOSYS_TIMEOUT_S, the bound of one flat run), as for the scored point's simulations
# (task.json `run_seconds`). Measured 2026-12-02 on a shared machine at a load of 125: s2s's skew stage did not finish
# its synthesis in 1,800 s; s2's took 973 s and its equivalence check 962 s at a load of 100 to 110.
MODULE_TIMEOUT_S = 5400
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


# --------------------------------------------------------------------------------------------- the equivalence check
# EVERY SCORED NETLIST IS CHECKED EQUIVALENT TO ITS MODULE BEFORE THE ABC SCRIPT (decided 2026-12-01; composed_asap7_v3).
# The allow-list of score/abc_script.py is not the only guard: a command can be wrong through a bug of its own, and
# the pinned script runs through the same code. For each module, in Yosys processes of their own:
#   gold       the module as the scored `abc -g ...` line receives it: the scored run's own lines up to that line
#              (read, `synth`, `dfflegalize`), run again in a fresh process, which makes the same module (the same
#              passes on the same text), then `write_rtlil` (`gold_script`). The scored run itself writes nothing
#              before its netlist: `write_rtlil` sorts the design, and the order reaches ABC.
#   gate       the module the scored netlist was written from: the scored run writes it (`write_rtlil`) after its
#              netlist (svgolf_seq_hier.ys @AFTER@).
#   miter      every flip-flop made an instance of a black box (`chtype`) and given the same name in gold and gate
#              (both files are sorted by name, so `rename -enumerate` numbers the same flip-flops alike: ABC never
#              touches a flip-flop or an instance), then every black-box instance (those flip-flops, the child
#              modules, the catalogue blocks) cut at its pins (`expose -evert` on the cells only: an input port for each
#              of its outputs, an output port for each of its inputs, named by the instance and the pin); `miter
#              -equiv -flatten` on the two: a combinational miter whose `trigger` is 1 where any output, flip-flop D
#              or child input differs. Built by Yosys, then simplified by Yosys's own `opt -fast` (a comparison of a
#              signal with itself is a constant, identical cells merge), which leaves a module that is only wiring
#              (an array of rows: 284,112 cut points in par's) nothing to compare; without it ABC trapped on the
#              miter of 1.1 million gates (measured).
#   proof      ABC's combinational equivalence checker `&cec -m` (SAT sweeping and SAT) on the miter, its verdict
#              written by ABC's `write_status` (snl_UNSAT: no input sets `trigger`, the module is PROVED; snl_SAT: an
#              input sets it; snl_UNK: undecided). `&cec` is in no script an entry may declare (score/abc_script.py)
#              and not in the pinned one, but it is ABC's code, in the same build, sharing ABC's AIG package and SAT
#              solvers with the script it checks. (`iprove` was tried first: whether it rewrites a proved miter's
#              output to the constant depends on the path it takes, so its network is no verdict: measured.)
#   search     Yosys's own SAT solver (`sat`, MiniSat inside Yosys: no ABC code) on the same miter, its process
#              stopped after EQUIV_SAT_S seconds (EQUIV_CEX_S when ABC did not prove it; `sat -timeout` relies on a
#              signal the WebAssembly build lacks, measured): it either proves the miter too (the module is then
#              proved by both, the second independently of ABC), finds an input where gold and gate differ (the
#              module is REFUSED, naming an output that differs; also when ABC said it was proved), or gives no
#              verdict (out of time, or of memory: recorded, the proof is ABC's alone). A module of more than
#              EQUIV_SAT_MAX_CELLS cells that ABC proved is not given to it (a SAT problem of millions of variables
#              ran two processes out of the 8 GiB they shared, measured): recorded as "skipped", the proof ABC's.
# A module ABC does not prove and Yosys's SAT neither proves nor refutes in its time is UNDECIDED: refused, never
# skipped. What it cannot check: anything before the `abc -g ...` line (Yosys's `synth`, whose own `abc -fast`
# runs the flow's fixed script, and `dfflegalize`), and the netlist file's agreement with the module it was written
# from (one process writes both, by Yosys's own writers, as for every score).
EQUIV_SAT_S = 60
EQUIV_CEX_S = 600
EQUIV_SAT_MAX_CELLS = 50000      # over it, Yosys's SAT runs only where ABC did not prove the module (memory)
EQUIV_MITER = """read_rtlil "{before}"
rename {top} gold
read_rtlil -nooverwrite "{after}"
rename {top} gate
read_rtlil -nooverwrite "{cut}"
setattr -mod -unset keep_hierarchy gold gate
chtype -map $_DFF_P_ \\eqcut_dff gold gate
rename -enumerate -pattern eqcut_ff_% gold/t:\\eqcut_dff
rename -enumerate -pattern eqcut_ff_% gate/t:\\eqcut_dff
expose -evert gold/c:* gate/c:*
miter -equiv -flatten{outcmp} gold gate miter
hierarchy -top miter
opt -fast
"""
# the flip-flop as a black box for the cut (the pins of $_DFF_P_)
EQUIV_CUT = ("attribute \\blackbox 1\nmodule \\eqcut_dff\n  wire input 1 \\C\n  wire input 2 \\D\n"
             "  wire output 3 \\Q\nend\n")
# ABC's verdict is the file `write_status` writes. After it the miter's one output is tied to 0 and the network
# strashed, so that ABC hands Yosys back an empty network: a miter of a million gates, mapped and read back into
# Yosys, ran the WebAssembly build out of its 4 GiB (s2's skew stage, 2026-12-01) after ABC had proved it.
EQUIV_ABC = """techmap
opt_clean
abc -g AND -script +strash;&get,-n;&cec,-m;write_status,{status};zeropo,-N,0;strash;&get,-n;&nf;&put
"""
ABC_STATUS = {"snl_UNSAT": "proved", "snl_SAT": "differs", "snl_UNK": "undecided"}   # and "no logic" (below)
EQUIV_SAT = """sat -prove trigger 0 -show-ports miter
"""


def gold_script(scored, before):
    """The scored run's script (filled svgolf_seq_hier.ys) up to its `abc -g ...` line, then `write_rtlil` of the
    module as that line receives it."""
    lines = scored.splitlines()
    k = next((i for i, ln in enumerate(lines) if ln.startswith("abc ")), None)
    if k is None:
        raise HierError("the composed flow's script has no `abc` line")
    return "\n".join(lines[:k] + [f'write_rtlil "{before}"']) + "\n"


def abc_verdict(path):
    """ABC's verdict on the miter, from the file `write_status` wrote: "proved" | "differs" | "undecided"."""
    with open(path) as fh:
        word = (fh.read().split() or [""])[0]
    if word not in ABC_STATUS:
        raise HierError(f"ABC's status file has no verdict ({word!r})")
    return ABC_STATUS[word]


def sat_verdict(log_text):
    """Yosys's `sat -prove trigger 0 -show-ports` on a miter made with -make_outcmp: ("proved" | "model" | "error",
    the outputs that differ in the model: the cmp_* ports at 0, by name)."""
    if "SAT proof finished - no model found: SUCCESS!" in log_text:
        return "proved", []
    if "SAT proof finished - model found: FAIL!" in log_text:
        return "model", re.findall(r"^\s*\\cmp_(\S+)\s+0\s+0\s+0\s*$", log_text, re.M)
    return "error", []


def output_words(port):
    """A compared output of the miter in words: a module output, a flip-flop's D, or a child's input (the cut's
    `<instance>.<pin>`)."""
    base, _, pin = port.rpartition(".")
    if base.startswith("eqcut_ff_") and pin == "D":
        return "the D input of a flip-flop"
    if base and pin:
        return f"input {pin} of instance {base}"
    return f"output {port}"


SAT_WORDS = {"timeout": "no verdict in its time", "failed": "no verdict (it ran out of memory or failed)",
             "error": "no verdict in its log", "skipped": "not run, the module being over its cap"}


def equivalence(yosys, name, d, scored, sat_s=None, netlist_text=None):
    """The equivalence check of one module whose scored run (`scored`, its filled script) ran in `d` and wrote
    after.il (`netlist_text`: its netlist, whose cells decide whether Yosys's SAT runs when ABC proved the module): a
    record {"verdict": "equivalent", "abc": "proved" | "undecided" | "no logic", "yosys_sat": "proved" | "timeout" | "failed" |
    "error" | "skipped", "sat_seconds", "cells", "seconds"}; raises HierError when the module is refused (a differing
    output named, or undecided)."""
    shown = show(name.lstrip("\\"))
    before, after, cut = (os.path.join(d, f) for f in ("before.il", "after.il", "eqcut.il"))
    with open(cut, "w") as fh:
        fh.write(EQUIV_CUT)
    t0 = time.time()
    status = os.path.join(d, "abc_status.txt")
    if re.search(r"[\s,;'\"]", status):
        raise HierError(f"module {shown}: the work directory's path {status!r} cannot be named in an ABC script")
    try:
        score.run_yosys(yosys, gold_script(scored, before), d, "equiv_gold", timeout=MODULE_TIMEOUT_S)
        score.run_yosys(yosys, EQUIV_MITER.format(before=before, after=after, cut=cut, top=name, outcmp="")
                        + EQUIV_ABC.format(status=status), d, "equiv_abc", timeout=MODULE_TIMEOUT_S)
        if os.path.isfile(status):
            abc = abc_verdict(status)
        else:
            # Yosys hands ABC nothing when the simplified miter has no logic left (gold and gate the same wiring):
            # its output is then a constant, which Yosys's SAT reads at once (below; required to prove it)
            with open(os.path.join(d, "equiv_abc.log"), errors="replace") as fh:
                if "Extracted 0 gates and 0 wires" not in fh.read():
                    raise HierError("ABC wrote no status file")
            abc = "no logic"
    except (score.ScoreError, HierError, OSError) as e:
        raise HierError(f"module {shown}: the equivalence check of its scored netlist could not run: {str(e)[-800:]}")
    abc_ok = abc == "proved"
    seconds = EQUIV_SAT_S if sat_s is None else sat_s
    if not abc_ok:
        seconds = max(seconds, EQUIV_CEX_S)
    cells = len(re.findall(r"^\s*\\\$_", netlist_text, re.M)) if netlist_text is not None else 0
    sat, bad = "skipped", []
    if not abc_ok or cells <= EQUIV_SAT_MAX_CELLS:
        try:
            score.run_yosys(yosys, EQUIV_MITER.format(before=before, after=after, cut=cut, top=name,
                                                      outcmp=" -make_outcmp") + EQUIV_SAT,
                            d, "equiv_sat", timeout=seconds)
            with open(os.path.join(d, "equiv_sat.log"), errors="replace") as fh:
                sat, bad = sat_verdict(fh.read())
        except score.ScoreError as e:
            # out of time, or out of memory (a SAT problem of millions of variables): no verdict from it
            sat = "timeout" if "timed out" in str(e) else "failed"
        except OSError:
            sat = "failed"
    rec = {"verdict": "equivalent", "abc": abc, "yosys_sat": sat, "sat_seconds": seconds, "cells": cells,
           "seconds": round(time.time() - t0, 1)}
    wrong = f"module {shown}: its scored netlist is not the module before the ABC script: "
    if sat == "model":
        what = output_words(bad[0]) if bad else "an output"
        raise HierError(wrong + f"{what} differs (Yosys's SAT found an input where they disagree"
                        + (f"; {len(bad)} compared outputs differ there" if len(bad) > 1 else "")
                        + ("; ABC's &cec had proved them equal: a bug in a tool" if abc_ok else
                           "; so did ABC's &cec" if abc == "differs" else "") + ")")
    if abc == "differs":
        raise HierError(wrong + "ABC's &cec found an input where they disagree"
                        + (" (Yosys's SAT proved them equal: the two engines disagree, a bug in a tool)"
                           if sat == "proved" else f" (Yosys's SAT did not name the output within {seconds} s)"))
    if not abc_ok and sat != "proved":
        raise HierError(f"module {shown}: the equivalence of its scored netlist and the module before the ABC script "
                        f"could not be decided (ABC's &cec: {abc}; Yosys's SAT: {SAT_WORDS[sat]}, {seconds} s): "
                        "the score is not made from an unchecked netlist")
    return rec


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


def synth_module(yosys, name, text, d, script=None, equiv=False, raw_abc=None):
    """Stage 2 on one module in a Yosys of its own: `text` (module_texts) in `d`, ABC with the declared `script`
    (None: the pinned one); with `equiv`, then the equivalence check of its netlist (`equivalence`). Returns (its
    netlist's text, the seconds it took, the check's record or None); raises HierError. `raw_abc` replaces the
    script's `-script` text unchecked: for a test that shows what the check refuses, never for a score."""
    os.makedirs(d, exist_ok=True)
    il, stat, netlist = (os.path.join(d, f) for f in ("module.il", "stat.json", "netlist.v"))
    with open(il, "w") as fh:
        fh.write(text)
    before, after = os.path.join(d, "before.il"), os.path.join(d, "after.il")
    script = score.fill_template(SEQ_HIER, {"@RTLIL@": f'"{il}"', "@TOP@": name, "@STAT@": f'"{stat}"',
                                            "@NETLIST@": f'"{netlist}"',
                                            "@ABCSCRIPT@": abc_fill(script) if raw_abc is None else f" -script {raw_abc}",
                                            "@AFTER@": f'write_rtlil "{after}"' if equiv else ""})
    t0 = time.time()
    shown = show(name.lstrip("\\"))
    try:
        score.run_yosys(yosys, script, d, "synth", timeout=MODULE_TIMEOUT_S)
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
        text = verilog_module(fh.read(), name)
    seconds = round(time.time() - t0, 1)
    rec = equivalence(yosys, name, d, script, netlist_text=text) if equiv else None
    if equiv:
        for f in (before, after):                     # large files, read once
            os.remove(f)
    return text, seconds, rec


def synthesize(sources, top, params, work, flat=False, yosys=None, jobs=None, progress=None, script=None,
               equiv=False, cache=None):
    """The two-stage flow with the SRAM black boxes: the netlist path and the run's facts. `flat`: canon.ys (the
    whole design flattened: a check-point run) and svgolf_seq.ys, with the pinned ABC script; else canon_hier.ys
    (every module kept) and stage 2 on every module in a Yosys of its own (module_texts, synth_module; `jobs` at once,
    hier_jobs), each with the declared ABC `script` (None: the pinned one), the netlist the modules' netlists one
    after the other, by name. With `equiv`, every module's netlist is checked equivalent to the module before the
    script (`equivalence`): a module that fails refuses the design (HierError); the facts give every module's
    record. `cache` (a dict the caller keeps, optional): stage 2 of a module whose name and text, script and `equiv`
    are those of one this run already synthesized is that one's (its netlist, seconds and record): stage 2 is a
    function of exactly those, so a second pass at another LAT (check.py `scored_hier`) synthesizes only the modules
    the parameter reaches."""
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
    results, seconds, checked = {}, {}, {}
    keys = {k: (todo[k][0], hashlib.sha256(todo[k][1].encode()).hexdigest(), canon_script, bool(equiv))
            for k in range(len(todo))}
    reused = [k for k in order if cache is not None and keys[k] in cache]
    for k in reused:
        name = show(todo[k][0].lstrip("\\"))
        results[k], seconds[name], rec = cache[keys[k]]
        if rec is not None:
            checked[name] = rec
        if progress:
            progress(f"hier: {name}: the same text as at the first pass: its netlist and check reused")
    with concurrent.futures.ThreadPoolExecutor(max_workers=n) as pool:
        futs = {pool.submit(synth_module, yosys, todo[k][0], todo[k][1], os.path.join(work, f"m{k:03d}"), script,
                            equiv): k
                for k in order if k not in reused}
        failed = None
        for f in concurrent.futures.as_completed(futs):
            if f.cancelled():                         # after a failure: the modules not started
                continue
            k = futs[f]
            name = show(todo[k][0].lstrip("\\"))
            try:
                results[k], seconds[name], rec = f.result()
                if rec is not None:
                    checked[name] = rec
                if cache is not None:
                    cache[keys[k]] = (results[k], seconds[name], rec)
            except HierError as e:
                if progress:
                    progress(f"hier: {name}: refused: {e}")
                if failed is None or k < failed[0]:
                    failed = (k, e)
                for g in futs:
                    g.cancel()
                continue
            if progress:
                progress(f"hier: synthesized {name} [{seconds[name]} s]" + (
                    f", its netlist equivalent to it before the ABC script (ABC's &cec {checked[name]['abc']}, "
                    f"Yosys's SAT {checked[name]['yosys_sat']}) [{checked[name]['seconds']} s]" if name in checked
                    else ""))
    if failed is not None:
        raise failed[1]
    with open(netlist, "w") as fh:
        fh.write("\n".join(results[k] for k in range(len(todo))))
    return netlist, dict(facts, netlist_sha256=score.sha256_file(netlist), jobs=n, module_seconds=seconds,
                         seconds=round(time.time() - t0, 1), **({"equivalence": checked} if equiv else {}))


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
        mod.text = m.group(0)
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


def compose(netlist_text, top, lib=None, pins=None, check_rule=True, progress=None, cache=None):
    """The composed columns of a hierarchical netlist: per module and in total. Raises RuleError / HierError.
    `cache` (a dict, kept by the caller): a module's weighing is reused when its text, its children's clock ports and
    its catalogue-timed pins are the same (score/abc_search.py, which weighs many mixtures of the same modules)."""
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
        key = w = None
        if cache is not None:
            kids = sorted({(k, tuple(sorted(clocks.get(k, ())))) for k, _, _ in mods[name].children})
            key = (name, hashlib.sha256(mods[name].text.encode()).hexdigest(), repr(sorted(pins_timed[0].items())),
                   repr(sorted(pins_timed[1].items())), repr(kids))
            w = cache.get(key)
        if w is None:
            w = weigh_module(mods[name], mods, table, clocks, lib, pins, pins_timed)
            if cache is not None:
                cache[key] = w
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


def score_design(sources, top, params, work, check_rule=True, progress=None, jobs=None, script=None, equiv=True,
                 cache=None):
    """Synthesize with the hierarchy kept at `params` (ABC with the declared `script`, None: the pinned one), every
    module's netlist checked equivalent to it before the script (`equiv`), and compose. Returns the columns with the
    flow's facts. `cache` (a dict the caller keeps across calls of one run, optional): a module synthesized or weighed
    before, with the same text and the same inputs, is not done again (`synthesize`, `compose`)."""
    netlist, facts = synthesize(sources, top, params, work, progress=progress, jobs=jobs, script=script, equiv=equiv,
                                cache=None if cache is None else cache.setdefault("synth", {}))
    if progress:
        progress(f"hier: synthesized at {params} [{facts['seconds']} s]")
    with open(netlist) as fh:
        cols = compose(fh.read(), top, check_rule=check_rule, progress=progress,
                       cache=None if cache is None else cache.setdefault("weigh", {}))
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
    ap.add_argument("--no-equiv", action="store_true", help="weigh without checking each module's netlist equivalent "
                    "to it before the ABC script (faster; a scored run always checks)")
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
            res = score_design(args.sources, args.top, params, work, progress=say, jobs=args.jobs, script=script,
                               equiv=not args.no_equiv)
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
