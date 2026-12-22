#!/usr/bin/env python3.12
"""svGolf exploration boards: the UNPROVED entries of the tasks that have no statement yet (kind `explore-stream`).

An exploration board is `leaderboard/explore/<task>.json`: the entries of one task, each a design file, its
declaration, and the composed score of a clean `check.py --unproved --declare` run. It is NOT a leaderboard: nothing
on it is proved, nothing on it is a record or par of a ranked board, and the site shows it apart from the proved
records, every number labelled `composed` and `unproved`. The entry named in the task's `par` line is the task's
reference point (the plain design), shown first.

    python3.12 leaderboard/exploreboard.py add --task gemm --name par --sv tasks/gemm/reference/par.sv \\
        --declare tasks/gemm/reference/par.json --result RESULT.json --title "..." --note "..." [--par] \\
        [--player HANDLE --assisted-by "TOOL OR MODEL" ...]
    python3.12 leaderboard/exploreboard.py verify [--task gemm]      # the files are the ones the entries were checked on
    python3.12 leaderboard/exploreboard.py show --task gemm
    python3.12 leaderboard/exploreboard.py dates [--check]           # the date each entry entered its board
    python3.12 leaderboard/exploreboard.py unrank --task gemm --name N --rule "..." --why "..."   # not ranked

`add` takes the result JSON of `python3.12 check.py tasks/<task> DESIGN.sv --unproved --declare DECLARE.json
--json RESULT.json` and refuses anything but a clean exploration run (stage `unproved`, `exploration`, a composed
score) of exactly these files. An entry with the same name is replaced.

AN ENTRY'S ABC SCRIPT (2026-12-02): an entry's declaration may name its own ABC script (`abc_script`, task gemm,
score/abc_script.py); its score keeps the script, in its canonical form, and its sha256 (`abc_script_of`); an entry
without one was scored with the pinned script.

A PLAYER'S ENTRY (2026-11-26) names its player (`player`, a handle) and the tools or AI systems that helped
(`assisted_by`, as a record does; `--assisted-by` once for each), and is held to the records' rules: a note of at
most NOTES_MAX characters, and a writeup, `leaderboard/explore/writeups/<task>/<name>.html`, of a record's writeup's
form (leaderboard.py `writeup_text_problems`: the title line `<h1>title</h1>`, then an HTML fragment the site renders
safely, site/writeup.py). The maintainers' own entries (no `player`) need neither. A writeup whose entry has no row
yet is a PENDING entry (`pending`, 2026-11-30): the state of a player's pull request until a maintainer adds the row
from the scored run; it is not listed and has no page, `verify` names it and checks its form.

WHEN AN ENTRY ENTERED ITS BOARD (2026-11-30; the site's score chart plots each entry at it): `leaderboard/explore/
entered.json`, {task: {name: {"entered": "YYYY-MM-DDTHH:MM:SSZ" (UTC), "from": "add" | "history"}}}. `add` records
the moment it adds a new name ("add"; an entry it replaces keeps its date). The entries on the boards before that
have the date of the commit (its commit date, UTC) that first added their name to the board file, read once from
the git history by `dates` ("history"), as site/gen_reference_dates.py reads the references' dates; an entry whose
first commit is not in the history fails it: no date is made up. `dates --check` (and the tests) hold the file to
the history: a "history" date is that commit's, an "add" date is not after it. Every entry needs a date
(`problems`).
"""
import argparse
import datetime
import hashlib
import importlib.util
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SVGOLF = os.path.dirname(HERE)
BOARD_DIR = os.path.join(HERE, "explore")
KIND = "explore-stream"
VERSION = 1
NOTES_MAX = 300                       # characters, a player's entry (leaderboard.py NOTES_SHORT_MAX, the records' rule)
SCORE_KEYS = ("label", "version", "area_um2", "area_e5um2", "period_ps", "cycles", "cycles_measured", "time_ps",
              "params", "job", "memory", "declared_period_ps", "period_source",
              "module_period_ps", "slowest_module", "flat_period_ps", "flat_period_at", "sram_area_um2", "sram_bits",
              "flops", "cells", "abc_script", "abc_script_sha256",
              # shown beside the score, not scored (2026-12-02): the weights' beats the scored job read, the small job;
              # gemm2's (2026-12-03): the rows the scored job read from each region and wrote, and their bits
              "weight_beats", "small_job", "traffic")
# a module's row of the check's hierarchy columns that an entry keeps (2026-12-01; site/build.py `entry_page`, the
# Schematics tab's Cells table): its name, instances, own cells and flip-flops, own area (1e-5 µm²) and own period
MODULE_KEYS = ("module", "instances", "cells", "flops", "area_e5um2", "period_ps")


class BoardError(Exception):
    pass


def sha256_file(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def task_names(tasks_dir=None):
    """The exploration tasks: every task directory whose task.json has the exploration kind."""
    tasks_dir = tasks_dir or os.path.join(SVGOLF, "tasks")
    out = []
    for t in sorted(os.listdir(tasks_dir)):
        path = os.path.join(tasks_dir, t, "task.json")
        if os.path.isfile(path):
            with open(path) as fh:
                if json.load(fh).get("kind") == KIND:
                    out.append(t)
    return out


def board_path(task, board_dir=None):
    return os.path.join(board_dir or BOARD_DIR, f"{task}.json")


def dates_path(board_dir=None):
    """The file of the dates the entries entered their boards (every exploration task's)."""
    return os.path.join(board_dir or BOARD_DIR, "entered.json")


DATES_COMMENT = ("When each exploration entry entered its board (UTC): `from` \"add\", the moment exploreboard.py "
                 "`add` added it; `from` \"history\", the commit date of the commit that first added its name to the "
                 "board file, read from the git history by `exploreboard.py dates`. The site's score chart plots the "
                 "entries at these dates.")


def load_dates(board_dir=None):
    """{task: {name: {"entered", "from"}}} (`dates_path`; {} without the file)."""
    path = dates_path(board_dir)
    if not os.path.isfile(path):
        return {}
    with open(path, encoding="utf-8") as fh:
        data = json.load(fh)
    return {k: v for k, v in data.items() if not k.startswith("_")}


def save_dates(dates, board_dir=None):
    os.makedirs(board_dir or BOARD_DIR, exist_ok=True)
    out = {"_comment": DATES_COMMENT, **{t: dict(sorted(v.items())) for t, v in sorted(dates.items()) if v}}
    with open(dates_path(board_dir), "w", encoding="utf-8") as fh:
        fh.write(json.dumps(out, indent=1, ensure_ascii=False) + "\n")


def entered(task, board_dir=None):
    """{name: the date it entered the board} of `task`'s entries that have one."""
    return {n: d["entered"] for n, d in load_dates(board_dir).get(task, {}).items()}


def utc_now():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def first_added(task, name, board_dir=None, root=None):
    """The commit date (UTC) of the oldest commit whose diff adds or removes `"name": "<name>"` in `task`'s board
    file, from the git history of the repository the file is in; None without such a commit (no history, or a
    shallow copy without it). A shallow copy's boundary commits are not counted: git shows such a commit as adding
    every line of the file, whatever the commits cut away before it did."""
    root = root or SVGOLF
    path = os.path.relpath(board_path(task, board_dir), root)
    env = dict(os.environ, GIT_OPTIONAL_LOCKS="0")
    try:
        out = subprocess.run(["git", "-C", root, "log", "--format=%ct %H", f'-S"name": "{name}"', "--", path],
                             capture_output=True, text=True, timeout=120, env=env)
        cut = subprocess.run(["git", "-C", root, "rev-parse", "--git-path", "shallow"],
                             capture_output=True, text=True, timeout=30, env=env)
    except (OSError, subprocess.SubprocessError):
        return None
    boundary = set()
    if cut.returncode == 0 and cut.stdout.strip():
        shallow = cut.stdout.strip()
        shallow = shallow if os.path.isabs(shallow) else os.path.join(root, shallow)
        try:
            with open(shallow, encoding="utf-8") as f:
                boundary = set(f.read().split())
        except OSError:
            pass
    rows = [line.split() for line in out.stdout.splitlines()] if out.returncode == 0 else []
    stamps = [r[0] for r in rows if len(r) == 2 and r[1] not in boundary]
    if not stamps:
        return None
    when = datetime.datetime.fromtimestamp(int(stamps[-1]), tz=datetime.timezone.utc)
    return when.strftime("%Y-%m-%dT%H:%M:%SZ")


def fill_dates(boards, dates, first=None):
    """`dates` with every entry of `boards` ({task: board}) dated: an entry with a date keeps it; one without gets
    its first commit's date (`first(task, name)`, `first_added` by default; "history"), or the generator fails
    (BoardError): no date is made up. Entries no longer on a board are dropped."""
    first = first or (lambda task, name: first_added(task, name))
    out, missing = {}, []
    for task, board in sorted(boards.items()):
        have = dates.get(task, {})
        for e in board["entries"]:
            if e["name"] in have:
                out.setdefault(task, {})[e["name"]] = have[e["name"]]
                continue
            when = first(task, e["name"])
            if when is None:
                missing.append(f"{task}: entry {e['name']}")
            else:
                out.setdefault(task, {})[e["name"]] = {"entered": when, "from": "history"}
    if missing:
        raise BoardError("no commit in the git history adds " + ", ".join(missing) + " to its board: the date it "
                         "entered cannot be read (an entry `add` adds records its date when it is added)")
    return out


def dates_problems(boards, dates, first=None):
    """Where `dates` disagrees with the git history (`first(task, name)`): a "history" date that is not the date of
    the commit that first added the entry, an "add" date after it. An entry whose commit is not in the history
    (a shallow copy, or an entry not committed yet) is not compared."""
    first = first or (lambda task, name: first_added(task, name))
    bad = []
    for task, board in sorted(boards.items()):
        for e in board["entries"]:
            d = dates.get(task, {}).get(e["name"])
            if d is None:
                continue
            when = first(task, e["name"])
            if when is None:
                continue
            if d.get("from") == "history" and d["entered"] != when:
                bad.append(f"{task}: entry {e['name']}: entered {d['entered']}, but the commit that first added it is "
                           f"of {when}")
            elif d.get("from") == "add" and d["entered"] > when:
                bad.append(f"{task}: entry {e['name']}: entered {d['entered']}, after the commit that first added it "
                           f"({when})")
    return bad


def writeup_path(task, name, board_dir=None):
    """Where the writeup of the entry `name` of `task`'s board is (it may not exist: the maintainers' entries have
    none)."""
    return os.path.join(board_dir or BOARD_DIR, "writeups", task, f"{name}.html")


def reference_writeups(task, root=None):
    """Whether a task explicitly supplies writeups for maintainer-owned board entries."""
    path = os.path.join(root or SVGOLF, "tasks", task, "task.json")
    try:
        with open(path, encoding="utf-8") as fh:
            data = json.load(fh)
    except (OSError, ValueError):
        return False
    return bool((data.get("explore") or {}).get("reference_writeups"))


def _leaderboard():
    """leaderboard.py as a module (its writeup checks), loaded by path as the tests load it."""
    spec = importlib.util.spec_from_file_location("svgolf_leaderboard_for_exploreboard",
                                                  os.path.join(HERE, "leaderboard.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def player_problems(task, e, board_dir=None, root=None):
    """What is wrong with a player's entry `e` beyond what every entry needs: its assisted-by list, its note's length,
    its writeup (missing, or not of a record's writeup's form). [] for one of the maintainers' entries."""
    if "player" not in e:
        return []
    bad, where = [], f"{task}: entry {e['name']}"
    if not (isinstance(e["player"], str) and e["player"].strip() == e["player"] and e["player"]):
        bad.append(f"{where}: its player is not a handle")
    if not (isinstance(e.get("assisted_by"), list) and all(isinstance(a, str) and a for a in e["assisted_by"])):
        bad.append(f"{where}: `assisted_by` is not a list of the tools or AI systems that helped")
    if len(e.get("note") or "") > NOTES_MAX:
        bad.append(f"{where}: its note has {len(e['note'])} characters, over the cap of {NOTES_MAX} (the story goes "
                   "in the writeup)")
    path = writeup_path(task, e["name"], board_dir)
    if not os.path.isfile(path):
        return bad + [f"{where}: a player's entry needs its writeup, {os.path.relpath(path, root or SVGOLF)}"]
    bad += [f"{where}: writeup: {p}" for p in writeup_form_problems(path, root)]
    return bad


def load(task, board_dir=None):
    """The board of `task` ({"task", "version", "entries"}); an empty one when there is no file."""
    path = board_path(task, board_dir)
    if not os.path.isfile(path):
        return {"task": task, "version": VERSION, "entries": []}
    with open(path) as fh:
        board = json.load(fh)
    if board.get("task") != task or board.get("version") != VERSION or not isinstance(board.get("entries"), list):
        raise BoardError(f"{path}: not an exploration board of {task} (version {VERSION})")
    return board


def abc_script_of(entry):
    """The ABC script an entry was scored with: its declared one (canonical form, score/abc_script.py) or None, the
    pinned script (2026-12-02: a declaration may name one; an entry made before has none)."""
    return (entry.get("score") or {}).get("abc_script")


def score_value(entry):
    """The composed score of an entry, exactly: area (1e-5 um^2) x cycles x period (ps). Lower is better."""
    s = entry["score"]
    if "votes" in s:
        return s["votes"]
    return s["area_e5um2"] * s["cycles"] * s["period_ps"]


def mm2ms(entry):
    """The composed score in mm^2 * ms per job (for display)."""
    if "votes" in entry["score"]:
        return score_value(entry)
    return score_value(entry) / 1e5 / 1e6 / 1e9


def is_ranked(entry):
    """Whether an entry is ranked: every entry but one marked `unranked` (`unrank`)."""
    return not entry.get("unranked")


def ordered(board):
    """The entries by score, best first (ties by name): the ranked ones, then the unranked ones (`unrank`), each by
    score."""
    return sorted(board["entries"], key=lambda e: (not is_ranked(e), score_value(e), e["name"]))


def ranked(board):
    """The ranked entries by score, best first (`ordered` without the unranked)."""
    return [e for e in ordered(board) if is_ranked(e)]


# NOT RANKED (2026-12-01): an entry whose design fails a rule that its record was made before, and that the check now
# enforces, stays on its board with its record, but is not ranked: no rank, never the best entry, not in the field
# of the others, its row and page marked with the reason. The first such rule: the memory buffers nothing (the
# entry left more beats due and not taken than the memory holds). A stronger state than `stale` (checked under an
# earlier rule, still ranked). Set by `unrank`; an entry made again from a clean run (`add`) is ranked again. With
# the measured number and the rule's bound (`count`, `bound`: whole numbers, both or neither), the board shows them
# beside the mark, so that a reader sees how far over the bound an entry is (one beat or tens of thousands).
UNRANK_KEYS = ("rule", "why", "since")
UNRANK_COUNTS = ("count", "bound")


def unrank(task, name, rule, why, since=None, board_dir=None, count=None, bound=None):
    """Mark the entry `name` of `task`'s board not ranked: {"rule": the rule it fails, "why": in words, "since":
    YYYY-MM-DD, and with `count` and `bound` the measured number against the rule's bound}. Its record stays."""
    if (count is None) != (bound is None):
        raise BoardError(f"{task}: entry {name}: give both the measured count and the bound, or neither")
    board = load(task, board_dir)
    e = next((x for x in board["entries"] if x["name"] == name), None)
    if e is None:
        raise BoardError(f"{task}: no entry {name}")
    if e.get("par"):
        raise BoardError(f"{task}: par is the board's reference point and is always ranked: make it again instead")
    e["unranked"] = {"rule": rule, "why": why, "since": since or utc_now()[:10]}
    if count is not None:
        e["unranked"].update(count=int(count), bound=int(bound))
    with open(board_path(task, board_dir), "w") as fh:
        fh.write(json.dumps(board, indent=1, sort_keys=True) + "\n")
    return board


def par_entry(board):
    return next((e for e in board["entries"] if e.get("par")), None)


def entry_from_result(task, name, sv, declare, result, title, note, par=False, root=None, player=None,
                      assisted_by=()):
    """The board entry of a clean exploration run `result` (check.py's JSON) on the files `sv` and `declare`
    (paths relative to the svGolf root `root`); with `player`, a player's entry, which also names `assisted_by`.
    The entry keeps the check's facts under `checked`, the hierarchy columns of each module among them (`modules`,
    MODULE_KEYS, since 2026-12-01). Raises BoardError when the run is not one."""
    root = root or SVGOLF
    if player is None and assisted_by:
        raise BoardError("`assisted_by` belongs to a player's entry: name the player")
    if player is not None and par:
        raise BoardError("par is the maintainers' plain design, never a player's entry")
    if result.get("task") != task:
        raise BoardError(f"the result is of task {result.get('task')!r}, not {task}")
    if not (result.get("exploration") and result.get("unproved_ok") and result.get("stage") == "unproved"):
        raise BoardError("the result is not a clean exploration run (stage `unproved` of check.py --unproved "
                         f"--declare): stage {result.get('stage')!r}, errors {result.get('errors')}")
    sc = result.get("score") or {}
    if sc.get("label") != "composed":
        raise BoardError("the result has no composed score (it was run with --no-score)")
    st = result.get("stages") or {}
    if sha256_file(os.path.join(root, sv)) != (st.get("source") or {}).get("sha256"):
        raise BoardError(f"{sv} is not the design the result was made on")
    if sha256_file(os.path.join(root, declare)) != (st.get("declare") or {}).get("sha256"):
        raise BoardError(f"{declare} is not the declaration the result was made on")
    netlist = [p for p in (st.get("explore") or {}).get("points") or [] if "seeds" in (p.get("netlist") or {})]
    if sc.get("cycles_measured") != sc.get("cycles"):
        raise BoardError("the result's cycles are not a measured count of the scored job (a run of an older check)")
    who = {} if player is None else {"player": player, "assisted_by": list(assisted_by)}
    hier = st.get("hier") or {}
    return {
        **who,
        "name": name, "title": title, "note": note, "par": bool(par), "proved": False,
        "sv": sv, "declare": declare,
        "sv_sha256": st["source"]["sha256"], "declare_sha256": st["declare"]["sha256"],
        "layout": st["declare"]["layout"], "cycles_formula": st["declare"]["cycles"],
        "score": {k: sc[k] for k in SCORE_KEYS if k in sc},
        "checked": {"points": [p["params"] for p in st["explore"]["points"]],
                    "netlist_points": [p["params"] for p in netlist],
                    "hier_rule": (st.get("hier") or {}).get("rule"),
                    "flow": {k: (st.get("hier") or {}).get("flow", {}).get(k)
                             for k in ("yosys_version", "rating_build", "canon_script_sha256", "script_sha256")},
                    "hier_script_sha256": (st.get("hier") or {}).get("hier_script_sha256"),
                    # every module's netlist checked equivalent to it before the ABC script (2026-12-02): by whom
                    **({"equivalence": equivalence_summary(hier["flow"]["equivalence"])}
                       if (hier.get("flow") or {}).get("equivalence") is not None else {}),
                    "ppa_version": (st.get("hier") or {}).get("ppa_version"),
                    # the hierarchy columns per module (score/hier.py `modules`: the entry page's Cells table)
                    **({"modules": [{k: m[k] for k in MODULE_KEYS if k in m} for m in hier["modules"]]}
                       if hier.get("modules") else {})},
    }


def equivalence_summary(records):
    """The board's summary of a scored run's equivalence check (score/hier.py `equivalence`, one record per module):
    how many modules, how many ABC's &cec proved, how many Yosys's own SAT proved too (independently of ABC)."""
    recs = list(records.values())
    return {"modules": len(recs), "equivalent": sum(r.get("verdict") == "equivalent" for r in recs),
            "abc_proved": sum(r.get("abc") == "proved" for r in recs),
            "yosys_sat_proved": sum(r.get("yosys_sat") == "proved" for r in recs),
            "seconds": round(sum(r.get("seconds") or 0 for r in recs), 1)}


def add(task, entry, board_dir=None, now=None):
    """Put `entry` on `task`'s board (an entry of the same name is replaced) and, for a new name, record the moment
    it entered (`now`, else the clock, UTC; "add"); a replaced entry keeps the date it first entered."""
    board = load(task, board_dir)
    if entry.get("par"):
        for e in board["entries"]:
            if e["name"] != entry["name"] and e.get("par"):
                raise BoardError(f"{e['name']} is already this board's par")
    board["entries"] = [e for e in board["entries"] if e["name"] != entry["name"]] + [entry]
    board["entries"].sort(key=lambda e: e["name"])
    os.makedirs(board_dir or BOARD_DIR, exist_ok=True)
    with open(board_path(task, board_dir), "w") as fh:
        fh.write(json.dumps(board, indent=1, sort_keys=True) + "\n")
    dates = load_dates(board_dir)
    if entry["name"] not in dates.get(task, {}):
        dates.setdefault(task, {})[entry["name"]] = {"entered": now or utc_now(), "from": "add"}
        save_dates(dates, board_dir)
    return board


def pending(task, board_dir=None):
    """The PENDING entries of a board (2026-11-30): the names of the writeups, writeups/<task>/<name>.html, that no
    entry of the board has yet. A player's pull request brings its design, declaration and writeup (the task README's
    "Submitting an entry"); a maintainer adds the row from the scored run on the rating setup (`add`). Until then
    the writeup is pending: not on the board, no page on the site, not a problem; `verify` names it, and its form is
    checked as a player's entry's writeup is."""
    wdir = os.path.dirname(writeup_path(task, "x", board_dir))
    if not os.path.isdir(wdir):
        return []
    names = {e["name"] for e in load(task, board_dir)["entries"]}
    return sorted(f[:-len(".html")] for f in os.listdir(wdir)
                  if f.endswith(".html") and not f.startswith(".") and f[:-len(".html")] not in names)


def writeup_form_problems(path, root=None):
    """The problems of a writeup file's form (leaderboard.py `writeup_text_problems`: the title line, the safe HTML,
    the formulas the site can render)."""
    lb = _leaderboard()
    with open(path, "rb") as fh:
        data = fh.read(lb.WRITEUP_SIZE_MAX + 1)
    return lb.writeup_text_problems(data, lb.site_denylist(root or SVGOLF), lb.writeup_renderer(root or SVGOLF))


def problems(task, board_dir=None, root=None):
    """What is wrong with a board, in words: an entry whose files are missing or changed, a board without its par,
    a name twice, an entry that claims a proof, an entry whose cycle count was not measured on the scored job, a
    player's entry that breaks the records' rules (`player_problems`), the writeup of one of the maintainers' entries
    (which have none), a file among the writeups that is no writeup, a pending entry's writeup of the wrong form. A
    writeup without its row is a pending entry (`pending`), not a problem. An entry checked under an earlier rule is
    not wrong, nor is its declaration re-declared for the current rule since: `stale` lists it."""
    root = root or SVGOLF
    try:
        board = load(task, board_dir)
    except (BoardError, ValueError) as e:
        return [str(e)]
    memory, version = task_memory(task, root), task_scoring(task, root).get("version")
    bad, seen = [], set()
    try:
        when = entered(task, board_dir)
    except (OSError, ValueError) as e:
        return [f"{dates_path(board_dir)}: {e}"]
    for e in board["entries"]:
        if e["name"] not in when:
            where = os.path.relpath(dates_path(board_dir), root)
            bad.append(f"{task}: entry {e['name']} has no date it entered the board ({where}: `exploreboard.py dates`)")
        if e["name"] in seen:
            bad.append(f"{task}: entry {e['name']} twice")
        seen.add(e["name"])
        if e.get("proved") is not False:
            bad.append(f"{task}: entry {e['name']} must be unproved")
        if (e.get("score") or {}).get("label") not in ("composed", "sum of gate arities"):
            bad.append(f"{task}: entry {e['name']} has an unsupported score label")
        if "votes" in (e.get("score") or {}):
            if not isinstance(e["score"].get("votes"), int) or not isinstance(e["score"].get("depth"), int):
                bad.append(f"{task}: entry {e['name']}: votes and depth must be integers")
        if "votes" not in (e.get("score") or {}) and (e.get("score") or {}).get("cycles_measured") != (e.get("score") or {}).get("cycles"):
            bad.append(f"{task}: entry {e['name']}: its cycles are not the measured count of the scored job (check it "
                       "again and `add` the new result)")
        for key in ("sv", "declare"):
            path = os.path.join(root, e[key])
            if not os.path.isfile(path):
                bad.append(f"{task}: entry {e['name']}: no file {e[key]}")
            elif key == "declare" and is_stale(e, memory, version):
                pass                         # re-declared for the current rule and not checked again yet: `stale`
            elif sha256_file(path) != e[f"{key}_sha256"]:
                bad.append(f"{task}: entry {e['name']}: {e[key]} is not the file the entry was checked on "
                           "(check it again and `add` the new result)")
        u = e.get("unranked")
        if u is not None and not (isinstance(u, dict) and set(u) in (set(UNRANK_KEYS),
                                                                     set(UNRANK_KEYS) | set(UNRANK_COUNTS))
                                  and all(isinstance(u[k], str) and u[k] for k in UNRANK_KEYS)
                                  and all(type(u.get(k, 0)) is int and u.get(k, 0) >= 0 for k in UNRANK_COUNTS)):
            bad.append(f"{task}: entry {e['name']}: `unranked` is {{{', '.join(UNRANK_KEYS)}}}, each a text, and "
                       f"optionally {{{', '.join(UNRANK_COUNTS)}}}, whole numbers")
        if u is not None and e.get("par"):
            bad.append(f"{task}: entry {e['name']}: par is always ranked")
        if e.get("par") and "player" in e:
            bad.append(f"{task}: entry {e['name']}: par is the maintainers' plain design, never a player's entry")
        bad += player_problems(task, e, board_dir, root)
    if board["entries"] and len([e for e in board["entries"] if e.get("par")]) != 1:
        bad.append(f"{task}: the board needs exactly one par entry")
    wdir = os.path.dirname(writeup_path(task, "x", board_dir))
    if os.path.isdir(wdir):
        rows = {e["name"]: e for e in board["entries"]}
        waiting = set(pending(task, board_dir))
        for f in sorted(os.listdir(wdir)):
            if f.startswith("."):
                continue
            name = f[:-len(".html")] if f.endswith(".html") else None
            if name is None:
                bad.append(f"{task}: writeups/{task}/{f} is no writeup (<entry name>.html)")
            elif name in waiting:
                bad += [f"{task}: writeups/{task}/{f} (a pending entry): {p}"
                        for p in writeup_form_problems(os.path.join(wdir, f), root)]
            elif name not in rows:
                bad.append(f"{task}: writeups/{task}/{f} is the writeup of no board entry")
            elif "player" in rows[name] or reference_writeups(task, root):
                bad += [f"{task}: writeups/{task}/{f}: {p}"
                        for p in writeup_form_problems(os.path.join(wdir, f), root)]
            else:
                bad.append(f"{task}: writeups/{task}/{f} is the writeup of no player's entry")
    return bad


def task_scoring(task, root=None):
    """The task's `scoring` (task.json), or {}."""
    path = os.path.join(root or SVGOLF, "tasks", task, "task.json")
    if not os.path.isfile(path):
        return {}
    with open(path) as fh:
        return json.load(fh).get("scoring") or {}


def task_memory(task, root=None):
    """The task's memory timing (task.json `scoring.memory`), or None."""
    return task_scoring(task, root).get("memory")


# why an entry was checked under an earlier rule than its task's (`stale_reason`): the short mark the site shows
STALE_MARKS = {"memory": "checked under the earlier memory rule",
               "composition": "checked under the earlier composition"}
STALE_WORDS = {"memory": "checked under the earlier memory rule (the memory in cycles)",
               "composition": "checked under the earlier composition (every module of a design synthesized in one "
                              "Yosys run, so that a module's netlist depended on its neighbours)"}


def stale_reason(entry, memory, version=None):
    """Why `entry` was checked under an earlier rule than the task's, or None: "memory", under another memory timing
    than the task's `memory` (the memory timed in picoseconds, decided 2026-11-30; an entry made before has none);
    "composition", under another composed score's version than the task's `version` (task.json `scoring.version`;
    composed_asap7_v3, 2026-12-02: every module in a Yosys of its own). Such an entry keeps its record until it is
    checked again under the current rule; one whose declaration does not hold there keeps it, marked."""
    sc = entry.get("score") or {}
    if memory is not None and sc.get("memory") != memory:
        return "memory"
    if version is not None and sc.get("version") != version:
        return "composition"
    return None


def unranked_count(entry):
    """The measured number against the rule's bound of a not-ranked entry, in words ("41 against a bound of 2"), or
    None (ranked, or marked without the numbers)."""
    u = entry.get("unranked") or {}
    return f"{u['count']:,} against a bound of {u['bound']:,}" if "count" in u else None


def is_stale(entry, memory, version=None):
    """Whether `entry` was checked under an earlier rule than the task's (`stale_reason`)."""
    return stale_reason(entry, memory, version) is not None


def stale(task, board_dir=None, root=None):
    """The entries of `task`'s board checked under an earlier rule, in words: they keep their record, the site marks
    them, and they are checked again when their files are re-declared."""
    memory, version, out = task_memory(task, root), task_scoring(task, root).get("version"), []
    for e in load(task, board_dir)["entries"]:
        if e.get("unranked"):
            n = unranked_count(e)
            out.append(f"{task}: entry {e['name']}: NOT RANKED{f' ({n})' if n else ''}: it fails {e['unranked']['rule']} "
                       f"({e['unranked']['why']}); its record stays, marked")
        why = stale_reason(e, memory, version)
        if why:
            path = os.path.join(root or SVGOLF, e["declare"])
            again = os.path.isfile(path) and sha256_file(path) != e["declare_sha256"]
            out.append(f"{task}: entry {e['name']}: {STALE_WORDS[why]}; its record stands until it is checked again"
                       + ("; its declaration has been re-declared for the current rule since" if again else ""))
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    a = sub.add_parser("add")
    a.add_argument("--task", required=True)
    a.add_argument("--name", required=True)
    a.add_argument("--sv", required=True)
    a.add_argument("--declare", required=True)
    a.add_argument("--result", required=True)
    a.add_argument("--title", required=True)
    a.add_argument("--note", default="")
    a.add_argument("--par", action="store_true")
    a.add_argument("--player", help="a player's entry: the player's handle")
    a.add_argument("--assisted-by", action="append", default=[], help="a tool or AI system that helped (once each)")
    v = sub.add_parser("verify")
    v.add_argument("--task")
    s = sub.add_parser("show")
    s.add_argument("--task", required=True)
    u = sub.add_parser("unrank", help="mark an entry not ranked: it fails a rule the check now enforces")
    u.add_argument("--task", required=True)
    u.add_argument("--name", required=True)
    u.add_argument("--rule", required=True, help="the rule, in words")
    u.add_argument("--why", required=True, help="what the entry does against it, the measured number included")
    u.add_argument("--since", help="YYYY-MM-DD (default today, UTC)")
    u.add_argument("--count", type=int, help="the measured number (with --bound)")
    u.add_argument("--bound", type=int, help="the rule's bound for that number (with --count)")
    d = sub.add_parser("dates", help="date the entries that have no date from the git history")
    d.add_argument("--check", action="store_true", help="only report: an entry without a date, a date the history "
                   "contradicts")
    args = ap.parse_args(argv)
    try:
        if args.cmd == "dates":
            boards = {t: load(t) for t in task_names()}
            dates = load_dates()
            if args.check:
                bad = [f"{t}: entry {e['name']} has no date" for t, b in boards.items() for e in b["entries"]
                       if e["name"] not in dates.get(t, {})] + dates_problems(boards, dates)
                for b in bad:
                    print(f"[FAIL] {b}")
                if not bad:
                    print(f"[ok] the dates of {sum(len(b['entries']) for b in boards.values())} entries")
                return 1 if bad else 0
            new = fill_dates(boards, dates)
            save_dates(new)
            print(f"[ok] wrote {os.path.relpath(dates_path(), SVGOLF)}: "
                  f"{sum(len(v) for v in new.values())} entries")
            return 0
        if args.cmd == "unrank":
            unrank(args.task, args.name, args.rule, args.why, args.since, count=args.count, bound=args.bound)
            print(f"[ok] {args.task}: {args.name}: not ranked ({args.rule})")
            return 0
        if args.cmd == "add":
            with open(args.result) as fh:
                result = json.load(fh)
            rel = [os.path.relpath(os.path.abspath(p), SVGOLF) for p in (args.sv, args.declare)]
            entry = entry_from_result(args.task, args.name, rel[0], rel[1], result, args.title, args.note, args.par,
                                      player=args.player, assisted_by=args.assisted_by)
            add(args.task, entry)
            print(f"[ok] {args.task}: {args.name}: {mm2ms(entry):.3f} mm2*ms per job (composed, unproved)")
            for p in player_problems(args.task, entry):
                print(f"[todo] {p}")
            return 0
        if args.cmd == "verify":
            names = [args.task] if args.task else task_names()
            bad = [b for t in names for b in problems(t)]
            for b in bad:
                print(f"[FAIL] {b}")
            for t in names:                                  # a writeup waiting for its row: reported, not refused
                for n in pending(t):
                    print(f"[pending] {t}: {n}: writeups/{t}/{n}.html has no row on the board yet (a maintainer adds "
                          "it from the scored run: `exploreboard.py add`); not listed, no page")
            for t in names:
                for s in stale(t):
                    print(f"[stale] {s}")
            if not bad:
                counts = ", ".join(
                    "{} ({} entries)".format(t, len(load(t)["entries"]))
                    for t in names
                ) or "none"
                print(f"[ok] exploration boards: {counts}")
            return 1 if bad else 0
        board = load(args.task)
        par = par_entry(board)
        for e in ordered(board):
            rel = (f"  {score_value(e) / score_value(par):.3f} x par" if par else "") + (
                f"  NOT RANKED ({unranked_count(e) or e['unranked']['why']})" if not is_ranked(e) else "")
            print(f"{e['name']:10s} {e['score']['area_um2'] / 1e6:8.4f} mm2  {e['score']['cycles']:>9d} cycles  "
                  f"{e['score']['period_ps']:5d} ps  {mm2ms(e):8.3f} mm2*ms{rel}{'  (par)' if e.get('par') else ''}"
                  + (f"  by {e['player']}" if "player" in e else ""))
        return 0
    except (BoardError, OSError, ValueError) as e:
        print(f"[FAIL] {e}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
