#!/usr/bin/env python3.12
"""The SRAM catalogue blocks' own timing, as score/sram_asap7.json carries it (`timing_sets`, each block's `timing`).

The numbers are read from the pinned upstream package's Liberty files (The-OpenROAD-Project/asap7_sram_0p0 at the
table's commit, generated/LIB/<block>.lib; BSD 3-Clause, the licence text in score/sram_asap7.LICENSE, the same
licence as the ASAP7 cell library the flow weighs every gate with): for each block, the clock-to-dataout arc
(`rising_edge`, related pin clk: cell_rise, cell_fall, rise_transition, fall_transition, over the clock's transition
and the dataout load) and the `setup_rising` constraints of its inputs ADDRESS, wd, read, write and banksel
(rise_constraint, fall_constraint, over the clock's transition and the input's). The files state ns and pF and their
tables are in those units. The 36 files hold 12 distinct sets (the timing is banded by depth and width); the table
keeps each set once. score/hier.py times a block's pins with them (decided 2026-11-30): a dataout is a start point at
its clock-to-dataout, an input an end point with its setup, read at the clock transition and the loads of the view.

    python3.12 score/sram_asap7_timing.py --write PKG     # PKG: a clone of the upstream package at the table's commit
    python3.12 score/sram_asap7_timing.py --check PKG     # the table's timing is what the files say
"""
import argparse
import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

import ppa  # noqa: E402  (its Liberty reader, nothing else)

TABLE = os.path.join(HERE, "sram_asap7.json")
INPUTS = ("ADDRESS", "wd", "read", "write", "banksel")
DELAY = ("cell_rise", "cell_fall", "rise_transition", "fall_transition")
CONSTRAINT = ("rise_constraint", "fall_constraint")


def _row(text):
    """A Liberty number list as the file writes it, spaces normalized ("0.005, 0.01, ...")."""
    text = text[0] if isinstance(text, list) else text
    nums = [x.strip() for x in str(text).replace('"', "").split(",")]
    [float(x) for x in nums]                                  # numbers, or ValueError
    return ", ".join(nums)


def floats(row):
    return [float(x) for x in row.split(",")]


def _table(tg, templates, what):
    """{"variables": [v1, v2], "index_1", "index_2", "values": [rows]} of a table group, its indices from the group or
    its template, the numbers as the file writes them (ns, pF)."""
    tpl = templates.get(tg.args[0] if tg.args else None)
    if tpl is None:
        raise ValueError(f"{what}: table {tg.kind} has no template")
    vals = tg.attrs["values"]
    vals = [vals] if isinstance(vals, str) else vals
    out = {"variables": [tpl["variable_1"], tpl["variable_2"]], "index_1": _row(tg.attrs.get("index_1") or tpl["index_1"]),
           "index_2": _row(tg.attrs.get("index_2") or tpl["index_2"]), "values": [_row(v) for v in vals]}
    if (len(out["values"]) != len(floats(out["index_1"]))
            or any(len(floats(r)) != len(floats(out["index_2"])) for r in out["values"])):
        raise ValueError(f"{what}: table {tg.kind} does not match its indices")
    return out


def block_timing(path):
    """The timing of the block in Liberty file `path`: {"clk_to_dataout": {table: ...}, "setup": {input: {table: ...}}}.
    A constraint the file does not state (a rising banksel has none in the pinned files) is absent."""
    with open(path) as fh:
        lib = ppa._parse_group_text(fh.read())
    if lib.attrs.get("time_unit") != "1ns" or lib.attrs.get("capacitive_load_unit") != ["1", "pf"]:
        raise ValueError(f"{path}: units {lib.attrs.get('time_unit')}, {lib.attrs.get('capacitive_load_unit')}: not ns "
                         "and pF")
    templates = {}
    for t in lib.find("lu_table_template"):
        templates[t.args[0]] = {k: t.attrs.get(k) for k in ("variable_1", "variable_2", "index_1", "index_2")}
    cells = lib.find("cell")
    if len(cells) != 1:
        raise ValueError(f"{path}: {len(cells)} cells")
    groups = {}
    for g in cells[0].children:
        if g.kind in ("pin", "bus") and g.args:
            groups[g.args[0]] = g
    out = {"clk_to_dataout": None, "setup": {}}
    for t in groups["dataout"].find("timing"):
        if t.attrs.get("related_pin") == "clk" and t.attrs.get("timing_type") == "rising_edge":
            out["clk_to_dataout"] = {k: _table(t.find(k)[0], templates, f"{path} dataout") for k in DELAY}
    if out["clk_to_dataout"] is None:
        raise ValueError(f"{path}: no rising_edge clk -> dataout arc")
    for name in INPUTS:
        for t in groups[name].find("timing"):
            if t.attrs.get("related_pin") == "clk" and t.attrs.get("timing_type") == "setup_rising":
                out["setup"][name] = {k: _table(t.find(k)[0], templates, f"{path} {name}") for k in CONSTRAINT
                                      if t.find(k)}
        if name not in out["setup"]:
            raise ValueError(f"{path}: no setup_rising constraint on {name}")
    return out


def timing_sets(pkg, table):
    """({set id: timing}, {block: set id}) for every block of the table, from the package's Liberty files."""
    sets, of = {}, {}
    for b in table["blocks"]:
        tm = block_timing(os.path.join(pkg, "generated", "LIB", f"{b['name']}.lib"))
        key = hashlib.sha256(json.dumps(tm, sort_keys=True).encode()).hexdigest()[:12]
        sets.setdefault(key, tm)
        of[b["name"]] = key
    return sets, of


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--write", metavar="PKG")
    g.add_argument("--check", metavar="PKG")
    args = ap.parse_args(argv)
    pkg = args.write or args.check
    with open(TABLE) as fh:
        table = json.load(fh)
    sets, of = timing_sets(pkg, table)
    if args.check:
        bad = [b["name"] for b in table["blocks"] if b.get("timing") != of[b["name"]]]
        if table.get("timing_sets") != sets or bad:
            print(f"sram_asap7_timing.py --check: the table's timing is not the package's ({len(bad)} blocks differ)",
                  file=sys.stderr)
            return 1
        print(f"sram_asap7_timing.py: {len(of)} blocks, {len(sets)} timing sets ok")
        return 0
    for b in table["blocks"]:
        b["timing"] = of[b["name"]]
    table["timing_sets"] = sets
    with open(TABLE, "w") as fh:
        fh.write(json.dumps(table, indent=1) + "\n")
    print(f"sram_asap7_timing.py: {len(of)} blocks, {len(sets)} timing sets written")
    return 0


if __name__ == "__main__":
    sys.exit(main())
