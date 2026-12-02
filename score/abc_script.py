#!/usr/bin/env python3.12
"""An entry's own ABC script (decided 2026-12-01): what a declaration may name, how it is checked, and how the flow
runs it. Used by task `gemm` (the declaration's `abc_script`); the ranked tasks run the pinned script only.

THE PINNED SCRIPT. The scoring flows run `abc -g AND,NAND,OR,NOR,XOR,XNOR,ANDNOT,ORNOT,MUX` with no script, so ABC
runs Yosys 0.53's built-in default (site/content/abc_scripts.json holds it as the rating build hands it over):

    strash; &get -n; &fraig -x; &put; scorr; dc2; dretime; strash; &get -n; &dch -f; &nf; &put

An entry without `abc_script` (absent or null) runs exactly that, byte for byte the flow without this rule.

A DECLARED SCRIPT is text in ABC's own command syntax, commands separated by `;`, words by spaces:

    strash; dc2; strash; &get -n; &st; &if -g; &st; &dch -f

The checker reads it with its own small parser (`parse`, never a shell and never ABC's reader) BEFORE anything runs,
and refuses it, naming the word, unless every rule below holds:

  - the characters are letters, digits, `&`, `-`, `;` and spaces; at most MAX_CHARS characters and MAX_COMMANDS
    commands; no empty command;
  - every command is one of ALLOWED, every flag one of that command's flags, at most once, a number flag followed by
    one decimal integer in its range, and nothing else: so no file name, no alias, no `source`, no shell (`!`), no
    history, no quoting can be written;
  - it starts with `strash` (the network arrives from Yosys as a logic network, and every allowed command works on
    the AIG `strash` makes); the `&` commands stand between an `&get -n` and the next `&put`, the others outside;
  - it ENDS in the `&` space (an `&get -n` without its `&put`), because the checker appends the FIXED TAIL
    `&nf; &put`: `&nf` maps the network onto the view's gates exactly as the pinned script does, and `&put` hands it
    back. The mapping is not the entry's to choose.

It is run as `abc -g <the same gates> -script +<commands>` (Yosys's own form of an inline script: `,` for a space,
`;` between commands; `yosys_argument`), every module of the entry with the same script, and the result records it
(`canonical`: one space between words, `; ` between commands) and its sha256.

WHY EACH COMMAND IS ALLOWED (ALLOWED: the flags it may carry and the reason it keeps the function). The list is an
allow-list read against the pinned build: the usage texts of the ABC linked into yosys.wasm (YosysHQ/abc at
e55d316cc9a7, the submodule of Yosys 0.53) and what each command does. Every command and every flag of the list,
numbers at both ends of their ranges, ran in the pinned build with the netlist checked equivalent to its input
(score/test_abc_script.py, the flow tests). What could not be justified stays out (REFUSED_EXAMPLES says why for the
ones a golfer is likely to try). A command of the list can still be wrong through a bug of its own: every scored
netlist is checked equivalent to its module before the script (score/hier.py `equivalence`), so the list is not the
only guard.

    python3.12 score/abc_script.py --check "strash; dc2; strash; &get -n; &dch -f"     # the verdict, the canonical
    python3.12 score/abc_script.py --table > score/abc_allowed.md                   # the allow-list as Markdown
"""
import argparse
import hashlib
import re
import sys

MAX_CHARS = 1000
MAX_COMMANDS = 40
TAIL = ("&nf", "&put")                 # appended by the checker: the mapping onto the view's gates, and back
PINNED = ("strash; &get -n; &fraig -x; &put; scorr; dc2; dretime; strash; &get -n; &dch -f; &nf; &put")

# command -> (space, {flag: None (a switch) or (lo, hi) (one integer)}, the reason it keeps the function).
# space: "aig" (the classic AIG, between `strash` and `&get -n`), "gia" (the & space), "in"/"out" (the moves)
ALLOWED = {
    "strash": ("aig", {}, "structural hashing: the network as an AIG of two-input ANDs, every node of the same "
               "function (its -i would complement the outputs, -r would take subgraphs from a record: not allowed)"),
    "balance": ("aig", {"-l": None, "-d": None, "-s": None, "-x": None},
                "AIG balancing: AND trees (with -x also XOR trees) rebuilt in another order of association; -d and "
                "-s allow duplicating logic to do so"),
    "rewrite": ("aig", {"-l": None, "-z": None},
                "DAG-aware rewriting: the logic of a 4-input cut replaced by a precomputed structure of the same "
                "truth table (-l keeps levels, -z takes replacements of equal cost)"),
    "refactor": ("aig", {"-N": (2, 12), "-l": None, "-z": None},
                 "refactoring: the cone of a node with at most N inputs collapsed to its function and factored again "
                 "(its -d, which uses don't-cares, is not allowed)"),
    "resub": ("aig", {"-K": (4, 16), "-N": (0, 3), "-l": None, "-z": None},
              "resubstitution: a node re-expressed by up to N new nodes over existing ones where their truth tables "
              "over its cut of K inputs agree (its -F, which uses observability don't-cares, is not allowed)"),
    "dc2": ("aig", {"-b": None, "-l": None},
            "the combination of rewriting, refactoring and balancing in one pass (-b internal balancing, -l levels)"),
    "drw": ("aig", {"-l": None, "-z": None}, "rewriting over the cuts of each node, replacements of the same "
            "function only"),
    "drf": ("aig", {"-l": None, "-z": None}, "refactoring over the cuts of each node, replacements of the same "
            "function only"),
    "&get": ("in", {"-n": None},
             "moves the AIG into the & space; only as `&get -n` (with the names of its inputs and outputs, by which "
             "Yosys reads the result back; with a file name it would read a file)"),
    "&put": ("out", {}, "moves the network back from the & space"),
    "&st": ("gia", {}, "structural hashing in the & space"),
    "&b": ("gia", {"-d": None, "-a": None, "-s": None}, "balancing in the & space (-d delay only, -a ANDs only, -s "
           "area held in delay mode)"),
    "&syn2": ("gia", {}, "a fixed script of rewriting and balancing in the & space"),
    "&dc2": ("gia", {"-l": None}, "dc2 in the & space"),
    "&dch": ("gia", {"-f": None},
             "structural choices: alternative structures merged into the network only where a SAT solver proves them "
             "equivalent, for the mapper to choose among (-f lighter synthesis; the pinned script runs `&dch -f`)"),
    "&fraig": ("gia", {"-x": None},
               "SAT sweeping: two nodes merged only when a SAT solver proves them equivalent, an undecided pair kept "
               "apart (only as `&fraig -x`, the pinned script's)"),
    "&if": ("gia", {"-g": None, "-K": (3, 8)},
            "only with -g: delay-oriented SOP balancing, the logic of each cut of up to K inputs rebuilt as a "
            "balanced sum of products of the same function (without -g it is a LUT mapper: refused)"),
    "&sopb": ("gia", {}, "SOP balancing of the network's cuts"),
    "&dsdb": ("gia", {}, "DSD balancing of the network's cuts"),
}
REQUIRED = {"&get": "-n", "&if": "-g"}
# what a golfer may try and why it is out (not the list of what is out: everything not in ALLOWED is)
REFUSED_EXAMPLES = {
    "fraig": "the classic SAT sweeper: its own usage text in the pinned build says \"known bugs: takes an UNSAT miter "
             "and returns a SAT one\" (`&fraig -x` is allowed)",
    "dch": "classic choices: only a classic mapper uses them, and refactoring refuses an AIG that has them (`&dch` is "
           "allowed)",
    "scorr": "sequential (latch correspondence): no flip-flop reaches ABC in this flow, so it does nothing here; it "
             "stays in the pinned script only",
    "dretime": "sequential (retiming of latches): as scorr",
    "&synch2": "a search of 2026-12-01 saw it fail in the pinned build in 4 of 400 runs (the WebAssembly program "
               "trapped, or Yosys exited 1); not admitted while that is not understood",
    "&nf": "the mapping is the fixed tail, appended by the checker",
    "map, amap, if, &if without -g, &lf, &jf, &mf": "other mappers: the mapping is fixed",
    "source, read, write, &r, &w, cec, miter, save, load": "files and I/O",
    "zero, zeropo, removepo, cone, trim, &cone, &trim": "they cut or replace outputs: the function changes",
    "exdc_set, mfs, mfs2, &mfs": "don't-cares from outside the network, or a mapped network's don't-care "
                                 "optimization",
    "&stochsyn, &deepsyn, &satsyn": "random searches bounded by time or seeds",
}


class ScriptError(ValueError):
    """The declared script is refused; the message names the word and the rule."""


def parse(script):
    """[[command, word, ...], ...] of a declared script, every rule of the module docstring checked; raises
    ScriptError naming the word."""
    if not isinstance(script, str):
        raise ScriptError("the ABC script is a string of ABC commands (or null for the pinned script)")
    if len(script) > MAX_CHARS:
        raise ScriptError(f"the ABC script has {len(script)} characters, over the cap of {MAX_CHARS}")
    bad = re.search(r"[^A-Za-z0-9&; -]", script)
    if bad:
        raise ScriptError(f"the ABC script has the character {bad.group(0)!r} at position {bad.start() + 1}: only "
                          "letters, digits, `&`, `-`, `;` and spaces are allowed (commands separated by `;`, words by "
                          "spaces)")
    parts = script.split(";")
    if len(parts) > MAX_COMMANDS:
        raise ScriptError(f"the ABC script has {len(parts)} commands, over the cap of {MAX_COMMANDS}")
    out, space = [], "aig"
    for k, part in enumerate(parts, 1):
        words = part.split()
        if not words:
            raise ScriptError(f"the ABC script's command {k} is empty (`;` separates commands; none may be empty)")
        cmd, args = words[0], words[1:]
        if cmd not in ALLOWED:
            why = next((v for key, v in REFUSED_EXAMPLES.items() if cmd in [x.strip() for x in key.split(",")]), None)
            raise ScriptError(f"the ABC script's command {k}, `{cmd}`, is not an allowed command"
                              + (f" ({why})" if why else "") + "; the allowed ones: " + ", ".join(ALLOWED))
        where, flags, _ = ALLOWED[cmd]
        if k == 1 and cmd != "strash":
            raise ScriptError(f"the ABC script starts with `{cmd}`: it starts with `strash` (the network arrives from "
                              "Yosys as a logic network; every allowed command works on the AIG `strash` makes)")
        seen, j = set(), 0
        while j < len(args):
            f = args[j]
            if f not in flags:
                raise ScriptError(f"the ABC script's command {k}, `{part.strip()}`: `{f}` is not an allowed flag of "
                                  f"`{cmd}`" + (f" (allowed: {' '.join(flags)})" if flags else " (it takes none)"))
            if f in seen:
                raise ScriptError(f"the ABC script's command {k}, `{part.strip()}`: the flag `{f}` twice")
            seen.add(f)
            if flags[f] is None:
                j += 1
                continue
            lo, hi = flags[f]
            if j + 1 >= len(args) or not re.fullmatch(r"[1-9][0-9]{0,2}|0", args[j + 1]):
                raise ScriptError(f"the ABC script's command {k}, `{part.strip()}`: `{f}` is followed by one integer "
                                  f"from {lo} to {hi}")
            if not lo <= int(args[j + 1]) <= hi:
                raise ScriptError(f"the ABC script's command {k}, `{part.strip()}`: `{f} {args[j + 1]}` is outside "
                                  f"{lo} to {hi}")
            j += 2
        if cmd in REQUIRED and REQUIRED[cmd] not in seen:
            raise ScriptError(f"the ABC script's command {k}, `{part.strip()}`: `{cmd}` only with `{REQUIRED[cmd]}`")
        if where == "in":
            if space != "aig":
                raise ScriptError(f"the ABC script's command {k}, `&get -n`, is already in the & space (an `&put` "
                                  "first)")
            space = "gia"
        elif where == "out":
            if space != "gia":
                raise ScriptError(f"the ABC script's command {k}, `&put`, is not in the & space (an `&get -n` first)")
            space = "aig"
        elif where != space:
            raise ScriptError(f"the ABC script's command {k}, `{cmd}`, "
                              + ("works in the & space: between `&get -n` and `&put`" if where == "gia" else
                                 "works on the classic AIG: after `&put`, not between `&get -n` and `&put`"))
        out.append([cmd] + args)
    if space != "gia":
        raise ScriptError("the ABC script ends outside the & space: it ends after an `&get -n` (with its last "
                          "commands in the & space), where the checker's fixed tail `&nf; &put` maps the network")
    return out


def canonical(script):
    """The declared script as the record keeps it: one space between words, `; ` between commands (ScriptError)."""
    return "; ".join(" ".join(c) for c in parse(script))


def sha256(script):
    """The sha256 of the canonical form (ScriptError)."""
    return hashlib.sha256(canonical(script).encode()).hexdigest()


def commands(script):
    """The commands ABC runs for the declared script, one a line: its own, then the fixed tail (ScriptError)."""
    return [" ".join(c) for c in parse(script)] + list(TAIL)


def yosys_argument(script):
    """The text after `abc ... -script` in the flow: Yosys's inline form `+cmd,word;cmd,...`, the fixed tail
    included (ScriptError). Yosys turns each `,` into a space; the words hold no `,`, `'` or `;` of their own."""
    return "+" + ";".join(",".join(c.split()) for c in commands(script))


def check(value):
    """A declaration's `abc_script` value: (canonical or None, None) or (None, why)."""
    if value is None:
        return None, None
    try:
        return canonical(value), None
    except ScriptError as e:
        return None, str(e)


def table_markdown():
    """The allow-list as a Markdown table (score/abc_allowed.md, which the task's rules link)."""
    out = ["| command | flags it may carry | why it keeps the function |", "|---|---|---|"]
    for cmd, (_, flags, why) in ALLOWED.items():
        fl = ", ".join(f"`{f}`" if r is None else f"`{f} <{r[0]}..{r[1]}>`" for f, r in flags.items())
        req = f" (`{REQUIRED[cmd]}` required)" if cmd in REQUIRED else ""
        out.append(f"| `{cmd}` | {fl or 'none'}{req} | {why} |")
    return "\n".join(out) + "\n"


def refused_markdown():
    out = ["| command | why it is not allowed |", "|---|---|"]
    for cmd, why in REFUSED_EXAMPLES.items():
        out.append(f"| {', '.join(f'`{c.strip()}`' for c in cmd.split(','))} | {why} |")
    return "\n".join(out) + "\n"


def table_file():
    """score/abc_allowed.md, whole: written by `--table`, held to this module by score/test_abc_script.py."""
    return ("# The ABC commands an entry's script may use\n\n"
            "Generated by `python3.12 score/abc_script.py --table > score/abc_allowed.md` from "
            "[`score/abc_script.py`](abc_script.py), which holds the rules; do not edit by hand. An entry "
            "of task `gemm` may declare `abc_script` ([the task's rule](../tasks/gemm/RULES.md#the-abc-script)): "
            "commands separated by "
            f"`;`, words by spaces, at most {MAX_COMMANDS} commands and {MAX_CHARS} characters. It starts with "
            "`strash`, the `&` commands stand between an `&get -n` and the next `&put`, and it ends in the `&` space, "
            "where the checker appends the fixed tail `&nf; &put` that maps the network onto the gates. Every "
            "command and flag below, numbers at both ends of their ranges, ran in the pinned build with the netlist "
            "checked equivalent to its input ([`score/test_abc_script.py`](test_abc_script.py)). A scored run "
            "checks every module's netlist so ([`score/hier.py`](hier.py), `equivalence`): the list is not the only "
            "guard.\n\n"
            "## Allowed\n\n" + table_markdown()
            + "\nEvery other command of the pinned build's ABC is refused, and so is every other flag. Some of them, "
              "and why:\n\n## Refused, for example\n\n" + refused_markdown())


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--check", metavar="SCRIPT")
    ap.add_argument("--table", action="store_true")
    args = ap.parse_args(argv)
    if args.table:
        print(table_file(), end="")
        return 0
    if args.check is None:
        ap.error("--check SCRIPT or --table")
    try:
        print(canonical(args.check))
        print(yosys_argument(args.check))
        return 0
    except ScriptError as e:
        print(f"refused: {e}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
