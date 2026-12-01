#!/usr/bin/env python3.12
"""The ABC scripts of the pinned flow, as the rating build hands them to ABC (the site's "ABC script" block, decided
2026-12-01: "we should include the abc script somewhere").

    python3.12 site/gen_abc_scripts.py --check     # capture them again and compare with site/content/abc_scripts.json
    python3.12 site/gen_abc_scripts.py --write     # capture them and write that file

WHAT IS RECORDED. The pinned flows never name an ABC script: `score/svgolf.ys` (combinational) and
`score/svgolf_seq.ys` (clocked) run `synth -flatten`, whose `abc -fast` pass maps the logic once, and then
`abc -g AND,NAND,...,MUX`; both passes take Yosys's built-in default script. Yosys writes that script, with the gate
library it generates, into a temporary directory and runs ABC on it; the rating build (score/yosys_wasm.py) does not
echo ABC's commands into its log, so the file itself is the record. For each flow this script runs the pinned flow on
one design of a task (score.py's own two processes: `score_once`), then the same flow again with each `abc` call
given `-showtmp -nocleanup` (which keep the temporary directory) and `synth` spelled out as the passes of its `fine`
and `check` stages, so that its `abc -fast` can carry the two flags, and requires the second run's scored netlist to be
the first's, byte for byte: the scripts read back are then the ones the pinned flow ran. Each script is ABC's
`abc.script` with its `echo` lines left out, one command a line, the trailing `;` dropped and the temporary
directory written `<abc-temp-dir>`, as Yosys's own log writes it; the gate library is `stdcells.genlib` as written.

THE CHECKS. tests/site/test_abc_scripts.py holds the file to the flow files (the sha256 of each and its `abc` lines,
without tools) and, where the rating build runs, to a fresh capture (this script's `capture`). The site build refuses a
file whose recorded flow files are not the tree's (site/build.py `abc_scripts`), so a change of a flow file without a
new capture fails the build instead of showing a stale script.
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
SVGOLF = os.path.dirname(HERE)
SCORE = os.path.join(SVGOLF, "score")
OUT = os.path.join(HERE, "content", "abc_scripts.json")
sys.path.insert(0, SCORE)
sys.dont_write_bytecode = True

# the flows and, for each, the design the capture runs (a task's reference at the task's scoring point: the script
# does not depend on the design, and a small one keeps the capture fast)
FLOWS = (
    ("combinational", "score/svgolf.ys", "comb", "tasks/add/reference/add_n.sv", "add"),
    ("clocked", "score/svgolf_seq.ys", "seq", "tasks/arbiter/reference/rr_mask.sv", "arbiter"),
)
TEMP = "<abc-temp-dir>"
# `synth`'s stages after `coarse`, as Yosys 0.53's `help synth` lists them for the options the flows pass (no -lut, no
# -noabc, no -flowmap, no -extra-map); the byte-for-byte comparison of the two netlists is what checks this list
FINE = ("opt -fast -full", "memory_map", "opt -full", "techmap", "opt -fast", "abc -fast", "opt -fast")


def sha256_file(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def abc_lines(flow_file):
    """The `abc` lines of a pinned flow file, as written (comments left out)."""
    with open(os.path.join(SVGOLF, flow_file)) as fh:
        return [ln.strip() for ln in fh if re.match(r"\s*abc\s", ln)]


def synth_line(script):
    (line,) = [ln for ln in script.splitlines() if ln.startswith("synth ")]
    return line


def kept(script):
    """The filled pinned script with `synth` spelled out and every `abc` call keeping its temporary directory."""
    out = []
    for ln in script.splitlines():
        if ln.startswith("synth "):
            out.append(f"{ln} -run begin:fine")
            out += [f"{x} -showtmp -nocleanup" if x.startswith("abc ") else x for x in FINE]
            out.append(f"{ln} -run check:")
        elif ln.startswith("abc "):
            out.append(f"{ln} -showtmp -nocleanup")
        else:
            out.append(ln)
    return "\n".join(out) + "\n"


def read_script(path, tmp):
    """ABC's script file: its commands, one a line, without the `echo` lines and the trailing `;`, the temporary
    directory as `<abc-temp-dir>`."""
    with open(path) as fh:
        lines = [ln.strip() for ln in fh.read().splitlines()]
    cmds = [ln[:-1].rstrip() if ln.endswith(";") else ln for ln in lines if ln and not ln.startswith("echo ")]
    return [c.replace(tmp, TEMP) for c in cmds]


def capture_flow(name, flow_file, flow, design, task, yosys):
    """{file, sha256, abc_lines, design, point, netlist_sha256, runs} of one flow (see the module's docstring)."""
    import score
    with open(os.path.join(SVGOLF, "tasks", task, "task.json")) as fh:
        tj = json.load(fh)
    top, params = tj["top"], tj["scoring"]["params"]
    work = tempfile.mkdtemp(prefix="svgolf-abc-")
    try:
        pinned = os.path.join(work, "pinned.v")
        rtlil = os.path.join(work, "canon.il")
        srcs, _ = score.gate_sources([os.path.join(SVGOLF, design)], work)
        score.score_once(srcs, top, params, yosys, netlist_out=pinned, rtlil_out=rtlil, flow=flow)
        template = score.FLOWS[flow][0]
        filled = score.render_script(rtlil, top, os.path.join(work, "stat.json"), os.path.join(work, "ltp.txt"),
                                     os.path.join(work, "kept.v"), template)
        ys = os.path.join(work, "kept.ys")
        with open(ys, "w") as fh:
            fh.write(kept(filled))
        log = os.path.join(work, "kept.log")
        proc = subprocess.run(score.yosys_argv(yosys) + ["-q", "-l", log, "-s", ys], cwd=work, capture_output=True,
                              text=True, timeout=1800)
        if proc.returncode != 0:
            raise SystemExit(f"{name}: yosys failed: {(proc.stderr or proc.stdout)[-2000:]}")
        same = sha256_file(pinned) == sha256_file(os.path.join(work, "kept.v"))
        if not same:
            raise SystemExit(f"{name}: the run that keeps ABC's files did not give the pinned flow's netlist: the "
                             "spelled-out synth (FINE) is not Yosys's any more")
        with open(log) as fh:
            dirs = re.findall(r"Running ABC command: .* -f (\S+)/abc\.script", fh.read())
        by = [f"{synth_line(filled).replace(top, '@TOP@')} (its abc -fast pass)"] + abc_lines(flow_file)
        if len(dirs) != len(by):
            raise SystemExit(f"{name}: {len(dirs)} ABC runs in the log, {len(by)} expected")
        runs = []
        for d, label in zip(dirs, by):
            full = d if os.path.isabs(d) else os.path.join(work, d)
            with open(os.path.join(full, "stdcells.genlib")) as fh:
                genlib = [ln.rstrip() for ln in fh.read().splitlines() if ln.strip()]
            runs.append({"by": label, "script": read_script(os.path.join(full, "abc.script"), d), "genlib": genlib})
        return {"file": flow_file, "sha256": sha256_file(os.path.join(SVGOLF, flow_file)),
                "abc_lines": abc_lines(flow_file), "design": design, "point": params,
                "netlist_sha256": sha256_file(pinned), "runs": runs}
    finally:
        shutil.rmtree(work, ignore_errors=True)


def capture(yosys=None):
    """The whole record (the file's content), made now with `yosys` (default: score.py's, the rating build unless
    $SVGOLF_YOSYS names another)."""
    import score
    yosys = score.yosys_bin(yosys)
    rating = score.is_rating_build(yosys)
    build = {"version_line": score.yosys_version(yosys), "rating_build": rating}
    if rating:
        build["module_sha256"] = score.wasm().PIN["wasm_sha256"]
    return {"_comment": ("The ABC scripts of the pinned flows as the build named in `build` hands them to ABC, and the "
                         "gate library it generates: written by site/gen_abc_scripts.py --write (its docstring says how "
                         "they are read back), checked by tests/site/test_abc_scripts.py, shown by the site (the ABC "
                         "script block of every record, reference and baseline page and of the rules page). Do not "
                         "edit: capture again."),
            "build": build,
            "flows": {name: capture_flow(name, f, flow, design, task, yosys)
                      for name, f, flow, design, task in FLOWS}}


def text(obj):
    return json.dumps(obj, indent=1, ensure_ascii=False) + "\n"


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--write", action="store_true", help=f"write {os.path.relpath(OUT, SVGOLF)}")
    g.add_argument("--check", action="store_true", help="compare a fresh capture with the file (exit 1 if different)")
    args = ap.parse_args(argv)
    got = capture()
    if not got["build"]["rating_build"]:
        print("gen_abc_scripts: not the rating build ($SVGOLF_YOSYS names another Yosys): the file records the rating "
              "build's scripts", file=sys.stderr)
        if args.write:
            return 2
    if args.write:
        with open(OUT, "w", encoding="utf-8") as fh:
            fh.write(text(got))
        print(f"wrote {os.path.relpath(OUT, SVGOLF)}")
        return 0
    with open(OUT, encoding="utf-8") as fh:
        want = json.load(fh)
    if got != want:
        print("gen_abc_scripts: the scripts the flow runs now differ from the file: python3.12 site/gen_abc_scripts.py "
              "--write, then review the diff", file=sys.stderr)
        return 1
    print("ok: the file is what the pinned flow hands ABC")
    return 0


if __name__ == "__main__":
    sys.exit(main())
