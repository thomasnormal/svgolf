#!/usr/bin/env python3.12
"""Tests of the exploration boards (leaderboard/exploreboard.py): what `add` takes and refuses, `problems`, the order,
and that an exploration task is no task of the leaderboard (no records, no par, no board).

    python3.12 tests/leaderboard/test_exploreboard.py
"""
import copy
import importlib.util
import json
import os
import shutil
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
SVGOLF = os.path.dirname(os.path.dirname(HERE))
sys.dont_write_bytecode = True


def load(name, rel):
    spec = importlib.util.spec_from_file_location(name, os.path.join(SVGOLF, rel))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


xb = load("svgolf_exploreboard_test", "leaderboard/exploreboard.py")
lb = load("svgolf_leaderboard_xb_test", "leaderboard/leaderboard.py")


class Board(unittest.TestCase):
    def setUp(self):
        self.root = tempfile.mkdtemp(prefix="svgolf-xb-test-")
        self.boards = os.path.join(self.root, "boards")
        for name, text in (("a.sv", "module gemm; endmodule\n"), ("a.json", '{"cycles": "n", "layout": null}\n')):
            with open(os.path.join(self.root, name), "w") as fh:
                fh.write(text)
        self.result = {
            "task": "gemm", "exploration": True, "unproved_ok": True, "stage": "unproved", "accepted": False,
            "score": {"label": "composed", "version": "composed_asap7_v1", "area_um2": 4000000.5,
                      "area_e5um2": 400000050000, "period_ps": 2100, "cycles": 4600000, "cycles_measured": 4600000,
                      "time_ps": 9660000000,
                      "params": {"LGE": 7, "LAT": 32}, "job": {"lgn": 12, "batch": 4096}, "module_period_ps": 2100,
                      "slowest_module": "gemm_row", "flat_period_ps": 2000, "flat_period_at": {"LGE": 2, "LAT": 3},
                      "sram_area_um2": 700000.0, "sram_bits": 1, "flops": 2, "cells": 3, "ranked": []},
            "stages": {"source": {"sha256": xb.sha256_file(os.path.join(self.root, "a.sv"))},
                       "declare": {"sha256": xb.sha256_file(os.path.join(self.root, "a.json")), "cycles": "n",
                                   "layout": "canonical"},
                       "hier": {"rule": "holds", "flow": {"yosys_version": "Y", "rating_build": True},
                                "ppa_version": "asap7_a0_v1", "hier_script_sha256": "h"},
                       "explore": {"points": [{"params": {"LGE": 2, "LAT": 3}, "netlist": {"seeds": []}},
                                              {"params": {"LGE": 3, "LAT": 2}, "netlist": {"skipped": "x"}}]}}}

    def tearDown(self):
        shutil.rmtree(self.root, ignore_errors=True)

    def entry(self, name="a", result=None, par=False):
        return xb.entry_from_result("gemm", name, "a.sv", "a.json", result or self.result, "A design", "note", par,
                                    root=self.root)

    def test_an_entry_is_a_clean_exploration_run_of_exactly_these_files(self):
        e = self.entry(par=True)
        self.assertEqual((e["name"], e["par"], e["proved"], e["score"]["label"]), ("a", True, False, "composed"))
        self.assertEqual(e["checked"]["points"], [{"LGE": 2, "LAT": 3}, {"LGE": 3, "LAT": 2}])
        self.assertEqual(e["checked"]["netlist_points"], [{"LGE": 2, "LAT": 3}])
        self.assertEqual(xb.score_value(e), 400000050000 * 4600000 * 2100)
        self.assertAlmostEqual(xb.mm2ms(e), 4.0000005 * 4600000 * 2100e-9, places=6)
        self.assertNotIn("modules", e["checked"])

    def test_an_entry_keeps_the_hierarchy_columns_of_each_module(self):
        """2026-12-01 (the entry page's Schematics tab, its Cells table): the check's per-module rows, the keys of
        MODULE_KEYS (the critical path and the gate count stay out)."""
        row = {"module": "gemm_rowf", "name": "gemm_rowf$1", "instances": 128, "cells": 900, "flops": 99,
               "area_e5um2": 12444000, "period_ps": 1617, "gates": 1, "critical": {"output": "q", "cells": 9}}
        self.result["stages"]["hier"]["modules"] = [row]
        e = self.entry()
        self.assertEqual(e["checked"]["modules"], [{"module": "gemm_rowf", "instances": 128, "cells": 900,
                                                    "flops": 99, "area_e5um2": 12444000, "period_ps": 1617}])

    def test_an_entry_keeps_its_abc_script(self):
        """2026-12-02: an entry scored with its own declared ABC script keeps it (canonical) and its sha256; one
        without keeps none, the pinned script."""
        self.assertIsNone(xb.abc_script_of(self.entry()))
        self.result["score"].update(abc_script="strash; dc2; &get -n", abc_script_sha256="ab" * 32)
        e = self.entry()
        self.assertEqual(xb.abc_script_of(e), "strash; dc2; &get -n")
        self.assertEqual(e["score"]["abc_script_sha256"], "ab" * 32)

    def test_an_entry_keeps_what_is_shown_beside_its_score(self):
        """2026-12-02: the weights' beats the scored job read and the small job's time (shown, not scored); an entry
        made before has neither, and its score is unchanged by them."""
        self.assertNotIn("weight_beats", self.entry()["score"])
        small = {"job": {"lgn": 12, "batch": 16}, "cycles": 363735, "time_ps": 382649220, "cycles_measured": 363735}
        self.result["score"].update(weight_beats=1048576, small_job=small)
        e = self.entry()
        self.assertEqual((e["score"]["weight_beats"], e["score"]["small_job"]), (1048576, small))
        self.assertEqual(xb.score_value(e), 400000050000 * 4600000 * 2100)

    def test_what_add_refuses(self):
        def bad(change):
            r = copy.deepcopy(self.result)
            change(r)
            with self.assertRaises(xb.BoardError) as cm:
                self.entry(result=r)
            return str(cm.exception)
        self.assertIn("not a clean exploration run", bad(lambda r: r.update(stage="explore", unproved_ok=False)))
        self.assertIn("not a clean exploration run", bad(lambda r: r.pop("exploration")))
        self.assertIn("no composed score", bad(lambda r: r.pop("score")))
        self.assertIn("is of task", bad(lambda r: r.update(task="matmul")))
        self.assertIn("not the design the result was made on", bad(lambda r: r["stages"]["source"].update(sha256="0")))
        self.assertIn("not the declaration", bad(lambda r: r["stages"]["declare"].update(sha256="0")))
        # the cycle count is the one measured by running the scored job: a result without it, or with another, is no entry
        self.assertIn("not a measured count of the scored job", bad(lambda r: r["score"].pop("cycles_measured")))
        self.assertIn("not a measured count of the scored job", bad(lambda r: r["score"].update(cycles_measured=1)))

    def test_the_board_its_order_and_its_problems(self):
        xb.add("gemm", self.entry("a", par=True), self.boards)
        fast = copy.deepcopy(self.result)
        fast["score"].update(cycles=4000000, cycles_measured=4000000)
        xb.add("gemm", self.entry("b", fast), self.boards)
        board = xb.load("gemm", self.boards)
        self.assertEqual([e["name"] for e in xb.ordered(board)], ["b", "a"])
        self.assertEqual(xb.par_entry(board)["name"], "a")
        self.assertEqual(xb.problems("gemm", self.boards, self.root), [])
        with self.assertRaises(xb.BoardError):                       # a second par
            xb.add("gemm", self.entry("c", par=True), self.boards)
        xb.add("gemm", self.entry("b", self.result), self.boards)    # the same name: replaced
        self.assertEqual(len(xb.load("gemm", self.boards)["entries"]), 2)
        with open(os.path.join(self.root, "a.sv"), "a") as fh:
            fh.write("// changed\n")
        self.assertTrue(all("is not the file the entry was checked on" in p
                            for p in xb.problems("gemm", self.boards, self.root)))
        board["entries"][0]["proved"] = True
        with open(xb.board_path("gemm", self.boards), "w") as fh:
            json.dump(board, fh)
        self.assertTrue(any("must be unproved" in p for p in xb.problems("gemm", self.boards, self.root)))
        board["entries"][1]["score"].pop("cycles_measured")
        with open(xb.board_path("gemm", self.boards), "w") as fh:
            json.dump(board, fh)
        self.assertTrue(any("not the measured count of the scored job" in p
                            for p in xb.problems("gemm", self.boards, self.root)))

    def test_a_players_entry_names_its_player_and_has_a_writeup(self):
        xb.add("gemm", self.entry("a", par=True), self.boards)
        self.assertNotIn("player", self.entry("a"))                   # the maintainers' entries: no player field
        e = xb.entry_from_result("gemm", "p", "a.sv", "a.json", self.result, "A design", "short", root=self.root,
                                 player="some-handle", assisted_by=["a tool"])
        self.assertEqual((e["player"], e["assisted_by"], e["par"]), ("some-handle", ["a tool"], False))
        with self.assertRaises(xb.BoardError):                       # assisted-by without a player
            xb.entry_from_result("gemm", "p", "a.sv", "a.json", self.result, "t", "n", root=self.root,
                                 assisted_by=["a tool"])
        with self.assertRaises(xb.BoardError):                       # a player's entry is never par
            xb.entry_from_result("gemm", "p", "a.sv", "a.json", self.result, "t", "n", True, root=self.root,
                                 player="some-handle")
        xb.add("gemm", e, self.boards)
        self.assertTrue(any("needs its writeup" in p for p in xb.problems("gemm", self.boards, self.root)))
        path = xb.writeup_path("gemm", "p", self.boards)
        os.makedirs(os.path.dirname(path))
        with open(path, "w") as fh:
            fh.write("<h1>A short title</h1>\n\n<p>What it is.</p>\n")
        self.assertEqual(xb.problems("gemm", self.boards, self.root), [])
        with open(path, "w") as fh:
            fh.write("A first line that is no title\n<p>x</p>\n")
        self.assertTrue(any("title line" in p for p in xb.problems("gemm", self.boards, self.root)))
        with open(path, "w") as fh:
            fh.write("<h1>A short title</h1>\n")
        e["note"] = "x" * (xb.NOTES_MAX + 1)                          # the records' rule: the story in the writeup
        xb.add("gemm", e, self.boards)
        self.assertTrue(any("over the cap of 300" in p for p in xb.problems("gemm", self.boards, self.root)))
        e["note"] = "short"
        xb.add("gemm", e, self.boards)
        with open(xb.writeup_path("gemm", "a", self.boards), "w") as fh:     # par is the maintainers': no writeup
            fh.write("<h1>A short title</h1>\n")
        self.assertEqual([p for p in xb.problems("gemm", self.boards, self.root)],
                         ["gemm: writeups/gemm/a.html is the writeup of no player's entry"])

    def test_a_writeup_without_its_row_is_a_pending_entry(self):
        """2026-11-30: a player's pull request brings the design, the declaration and the writeup; the row comes
        when a maintainer adds the entry from the scored run. Until then the writeup is a pending entry: no problem
        (the pull request's unit check passes), named by `pending` and by `verify`; its form is still checked. A file
        that is no writeup stays a problem."""
        xb.add("gemm", self.entry("a", par=True), self.boards)
        path = xb.writeup_path("gemm", "newcomer", self.boards)
        os.makedirs(os.path.dirname(path))
        with open(path, "w") as fh:
            fh.write("<h1>A new idea</h1>\n\n<p>What it is.</p>\n")
        self.assertEqual(xb.problems("gemm", self.boards, self.root), [])
        self.assertEqual(xb.pending("gemm", self.boards), ["newcomer"])
        with open(path, "w") as fh:
            fh.write("No title line\n<p>x</p>\n")
        self.assertTrue(any("(a pending entry)" in p and "title line" in p
                            for p in xb.problems("gemm", self.boards, self.root)))
        e = xb.entry_from_result("gemm", "newcomer", "a.sv", "a.json", self.result, "A new idea", "short",
                                 root=self.root, player="some-handle", assisted_by=["a tool"])
        with open(path, "w") as fh:
            fh.write("<h1>A new idea</h1>\n\n<p>What it is.</p>\n")
        xb.add("gemm", e, self.boards)                              # its row: listed, no longer pending
        self.assertEqual(xb.pending("gemm", self.boards), [])
        self.assertEqual(xb.problems("gemm", self.boards, self.root), [])
        with open(os.path.join(os.path.dirname(path), "notes.txt"), "w") as fh:
            fh.write("x\n")
        self.assertEqual(xb.problems("gemm", self.boards, self.root),
                         ["gemm: writeups/gemm/notes.txt is no writeup (<entry name>.html)"])

    def test_add_records_when_an_entry_entered_and_a_replaced_entry_keeps_its_date(self):
        xb.add("gemm", self.entry("a", par=True), self.boards, now="2026-12-01T10:00:00Z")
        xb.add("gemm", self.entry("b"), self.boards)                           # the clock
        dates = xb.load_dates(self.boards)["gemm"]
        self.assertEqual(dates["a"], {"entered": "2026-12-01T10:00:00Z", "from": "add"})
        self.assertRegex(dates["b"]["entered"], r"^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ$")
        self.assertEqual(dates["b"]["from"], "add")
        xb.add("gemm", self.entry("a", par=True), self.boards, now="2026-12-09T00:00:00Z")    # replaced: date kept
        self.assertEqual(xb.entered("gemm", self.boards)["a"], "2026-12-01T10:00:00Z")
        self.assertEqual(xb.problems("gemm", self.boards, self.root), [])
        os.remove(xb.dates_path(self.boards))                                   # every entry needs its date
        self.assertEqual(sorted(p for p in xb.problems("gemm", self.boards, self.root) if "has no date" in p),
                         [f"gemm: entry {n} has no date it entered the board (boards/entered.json: `exploreboard.py "
                          "dates`)" for n in ("a", "b")])

    def test_the_generator_dates_from_the_history_and_never_makes_a_date_up(self):
        boards = {"gemm": {"entries": [{"name": "a"}, {"name": "b"}, {"name": "c"}]}}
        have = {"gemm": {"a": {"entered": "2026-11-26T04:12:21Z", "from": "history"},
                         "gone": {"entered": "2026-11-20T00:00:00Z", "from": "add"}}}
        history = {"a": "2026-11-26T04:12:21Z", "b": "2026-11-27T00:53:49Z", "c": None}
        with self.assertRaises(xb.BoardError) as cm:                 # c: no commit adds it
            xb.fill_dates(boards, have, first=lambda task, name: history[name])
        self.assertIn("gemm: entry c", str(cm.exception))
        self.assertNotIn("entry b", str(cm.exception))
        boards["gemm"]["entries"].pop()
        got = xb.fill_dates(boards, have, first=lambda task, name: history[name])
        self.assertEqual(got, {"gemm": {"a": {"entered": "2026-11-26T04:12:21Z", "from": "history"},
                                        "b": {"entered": "2026-11-27T00:53:49Z", "from": "history"}}})   # gone dropped
        # the history check: a "history" date is the first commit's, an "add" date not after it
        self.assertEqual(xb.dates_problems(boards, got, first=lambda task, name: history[name]), [])
        got["gemm"]["b"]["entered"] = "2026-11-28T00:00:00Z"
        self.assertEqual(len(xb.dates_problems(boards, got, first=lambda task, name: history[name])), 1)
        got["gemm"]["b"] = {"entered": "2026-11-27T00:50:00Z", "from": "add"}            # added, then committed
        self.assertEqual(xb.dates_problems(boards, got, first=lambda task, name: history[name]), [])
        got["gemm"]["b"] = {"entered": "2026-11-27T01:00:00Z", "from": "add"}            # after its commit: wrong
        self.assertEqual(len(xb.dates_problems(boards, got, first=lambda task, name: history[name])), 1)

    def test_an_entry_checked_under_another_memory_is_stale(self):
        """The task's `scoring.memory` (the memory timed in picoseconds, decided 2026-11-30): an entry made before, with
        no `memory` in its score, or under other constants, is listed as stale (its record stands, nothing is wrong
        with the board); one made under the task's is not."""
        os.makedirs(os.path.join(self.root, "tasks", "gemm"))
        with open(os.path.join(self.root, "tasks", "gemm", "task.json"), "w") as fh:
            json.dump({"scoring": {"memory": {"tlat_ps": 40000, "tbeat_ps": 1875}}}, fh)
        xb.add("gemm", self.entry(par=True), self.boards)
        self.assertEqual(xb.problems("gemm", self.boards, self.root), [])
        self.assertTrue(any("earlier memory rule" in p for p in xb.stale("gemm", self.boards, self.root)))
        r = copy.deepcopy(self.result)
        r["score"]["memory"] = {"tlat_ps": 40000, "tbeat_ps": 1875}
        r["score"]["declared_period_ps"], r["score"]["period_source"] = None, "measured"
        xb.add("gemm", self.entry(result=r, par=True), self.boards)
        e = xb.load("gemm", self.boards)["entries"][0]
        self.assertEqual((e["score"]["memory"], e["score"]["period_source"]), ({"tlat_ps": 40000, "tbeat_ps": 1875},
                                                                              "measured"))
        self.assertEqual(xb.stale("gemm", self.boards, self.root), [])
        r["score"]["memory"] = {"tlat_ps": 64000, "tbeat_ps": 2000}        # the constants the rule was decided with
        xb.add("gemm", self.entry(result=r, par=True), self.boards)
        with open(os.path.join(self.root, "a.json"), "a") as fh:    # re-declared since, not checked again yet
            fh.write("\n")
        self.assertEqual(xb.problems("gemm", self.boards, self.root), [])
        self.assertTrue(any("re-declared" in s for s in xb.stale("gemm", self.boards, self.root)))
        with open(os.path.join(self.root, "a.sv"), "a") as fh:      # a changed design is wrong all the same
            fh.write("\n")
        self.assertTrue(any("is not the file" in p for p in xb.problems("gemm", self.boards, self.root)))
        self.assertEqual(len(xb.stale("gemm", self.boards, self.root)), 1)

    def test_an_entry_made_under_another_composition_is_stale(self):
        """The task's `scoring.version` (composed_asap7_v3, 2026-12-02: every module in a Yosys of its own): an entry
        made under another composed version keeps its record, listed as checked under the earlier composition (a
        declaration that no longer holds under the current one leaves it there); the memory's rule is said first."""
        os.makedirs(os.path.join(self.root, "tasks", "gemm"))
        memory = {"tlat_ps": 40000, "tbeat_ps": 1875}
        with open(os.path.join(self.root, "tasks", "gemm", "task.json"), "w") as fh:
            json.dump({"scoring": {"memory": memory, "version": "composed_asap7_v3"}}, fh)
        r = copy.deepcopy(self.result)
        r["score"].update(memory=memory, version="composed_asap7_v2")
        xb.add("gemm", self.entry(result=r, par=True), self.boards)
        e = xb.load("gemm", self.boards)["entries"][0]
        self.assertEqual(xb.stale_reason(e, memory, "composed_asap7_v3"), "composition")
        self.assertEqual(xb.problems("gemm", self.boards, self.root), [])
        (said,) = xb.stale("gemm", self.boards, self.root)
        self.assertIn("checked under the earlier composition", said)
        r["score"]["version"] = "composed_asap7_v3"
        xb.add("gemm", self.entry(result=r, par=True), self.boards)
        self.assertEqual(xb.stale("gemm", self.boards, self.root), [])
        r["score"].pop("memory")
        r["score"]["version"] = "composed_asap7_v1"
        self.assertEqual(xb.stale_reason(self.entry(result=r), memory, "composed_asap7_v3"), "memory")

    def test_an_entry_that_fails_an_enforced_rule_is_listed_not_ranked(self):
        """`unrank` (2026-12-01; the first rule: the memory buffers nothing): the entry keeps its record and its row,
        after every ranked one, never the best; with the measured number and the bound beside the mark; par refused."""
        xb.add("gemm", self.entry("a", par=True), self.boards)
        fast = copy.deepcopy(self.result)
        fast["score"].update(cycles=4000000, cycles_measured=4000000)
        xb.add("gemm", self.entry("b", fast), self.boards)
        with self.assertRaises(xb.BoardError):
            xb.unrank("gemm", "a", "the hold bound", "x", board_dir=self.boards)
        with self.assertRaises(xb.BoardError):                       # the count without its bound
            xb.unrank("gemm", "b", "the hold bound", "x", board_dir=self.boards, count=41)
        xb.unrank("gemm", "b", "the memory's hold bound", "41 beats due and not taken at the scored point",
                  since="2026-12-01", board_dir=self.boards, count=41, bound=2)
        board = xb.load("gemm", self.boards)
        b = next(e for e in board["entries"] if e["name"] == "b")
        self.assertEqual(b["unranked"], {"rule": "the memory's hold bound", "since": "2026-12-01", "count": 41,
                                         "bound": 2, "why": "41 beats due and not taken at the scored point"})
        self.assertFalse(xb.is_ranked(b))
        self.assertEqual([e["name"] for e in xb.ordered(board)], ["a", "b"])          # b scores better, listed after
        self.assertEqual([e["name"] for e in xb.ranked(board)], ["a"])
        self.assertEqual(xb.unranked_count(b), "41 against a bound of 2")
        self.assertEqual(xb.problems("gemm", self.boards, self.root), [])
        b["unranked"]["count"] = "41"
        with open(xb.board_path("gemm", self.boards), "w") as fh:
            json.dump(board, fh)
        self.assertTrue(any("`unranked` is" in p for p in xb.problems("gemm", self.boards, self.root)))
        xb.add("gemm", self.entry("b", fast), self.boards)                           # made again: ranked again
        self.assertTrue(all(xb.is_ranked(e) for e in xb.load("gemm", self.boards)["entries"]))

    def test_an_empty_board(self):
        self.assertEqual(xb.load("gemm", self.boards)["entries"], [])
        self.assertEqual(xb.problems("gemm", self.boards, self.root), [])


class Repository(unittest.TestCase):
    def test_an_exploration_task_is_no_task_of_the_leaderboard(self):
        names = xb.task_names()
        self.assertIn("gemm", names)
        for t in names:
            self.assertNotIn(t, lb.all_task_names(lb.DEFAULT_TASKS))
            self.assertTrue(lb.is_explore_task(lb.DEFAULT_TASKS, t))
            self.assertFalse(os.path.isdir(os.path.join(SVGOLF, "leaderboard", "data", t)))
        self.assertFalse(lb.is_explore_task(lb.DEFAULT_TASKS, "matmul"))
        self.assertIn("matmul", lb.all_task_names(lb.DEFAULT_TASKS))

    def test_the_boards_in_the_repository_are_sound(self):
        for t in xb.task_names():
            with self.subTest(task=t):
                self.assertEqual(xb.problems(t), [])
                board = xb.load(t)
                with open(os.path.join(SVGOLF, "tasks", t, "task.json")) as fh:
                    task = json.load(fh)
                listed = {(os.path.normpath(os.path.join("tasks", t, e["sv"])),
                           os.path.normpath(os.path.join("tasks", t, e["declare"])))
                          for e in task.get("entries", [])}
                for e in board["entries"]:
                    self.assertIn((os.path.normpath(e["sv"]), os.path.normpath(e["declare"])), listed)
                    if "votes" in e["score"]:
                        self.assertEqual(e["score"]["label"], "sum of gate arities")
                        self.assertIsInstance(e["score"]["votes"], int)
                        self.assertIsInstance(e["score"]["depth"], int)
                        self.assertEqual(e["checked"]["description"],
                                         "guaranteed probability upper bounds over all 65,536 input pairs")
                        continue
                    memory = task["scoring"].get("memory")
                    if memory and not xb.is_stale(e, memory, task["scoring"].get("version")):  # LAT follows the period
                        want = dict(task["scoring"]["params"], LAT=-(-memory["tlat_ps"] // e["score"]["period_ps"]))
                        self.assertEqual(e["score"]["params"], want)
                        self.assertEqual(e["score"]["period_ps"], max(e["score"]["module_period_ps"],
                                                                      e["score"].get("declared_period_ps") or 0))
                    else:
                        self.assertEqual(e["score"]["params"]["LGE"], task["scoring"]["params"]["LGE"])
                    self.assertEqual(e["score"]["job"], task["scoring"]["job"])
                    self.assertEqual(e["checked"]["hier_rule"], "holds")
                    self.assertTrue(e["checked"]["flow"]["rating_build"])
                    self.assertTrue(e["checked"]["netlist_points"])
                    self.assertEqual(e["score"]["cycles_measured"], e["score"]["cycles"])
                    # a player's entry is marked so in task.json too (gen.py leaves its files alone)
                    mine = next(x for x in task["entries"]
                                if os.path.normpath(os.path.join("tasks", t, x["sv"])) == os.path.normpath(e["sv"]))
                    self.assertEqual(mine.get("player"), e.get("player"))
                    if "player" in e:
                        self.assertTrue(os.path.isfile(xb.writeup_path(t, e["name"])))


    def test_a_shallow_copy_boundary_commit_does_not_date_an_entry(self):
        """In a shallow copy git shows the boundary commit as adding the whole board file. `first_added` must not
        read an entry's date from it: with the history cut after the commit that added the entry there is no date
        (None), also when the boundary commit is the one that added it, and with that commit inside the copy the
        date is that commit's."""
        import subprocess
        work = tempfile.mkdtemp(prefix="svgolf-xb-shallow-")
        self.addCleanup(shutil.rmtree, work, ignore_errors=True)
        src, env = os.path.join(work, "src"), dict(os.environ, GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_SYSTEM=os.devnull)

        def git(cwd, *args, date=None):
            e = dict(env, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@example.invalid", GIT_COMMITTER_NAME="t",
                     GIT_COMMITTER_EMAIL="t@example.invalid")
            if date:
                e.update(GIT_AUTHOR_DATE=date, GIT_COMMITTER_DATE=date)
            subprocess.run(["git", "-C", cwd, *args], check=True, capture_output=True, env=e)

        os.makedirs(os.path.join(src, "boards"))
        git(src, "init", "-q")
        board = os.path.join("boards", "t.json")
        steps = [('{"entries": []}', "2026-01-01T00:00:00Z"),
                 ('{"entries": [], "note": 1}', "2026-01-02T00:00:00Z"),
                 ('{"entries": [{"name": "a"}], "note": 1}', "2026-01-03T00:00:00Z"),
                 ('{"entries": [{"name": "a"}], "note": 2}', "2026-01-04T00:00:00Z")]
        for text, date in steps:
            with open(os.path.join(src, board), "w", encoding="utf-8") as f:
                f.write(text)
            git(src, "add", board)
            git(src, "commit", "-q", "-m", "step", date=date)
        full = xb.first_added("t", "a", board_dir=os.path.join(src, "boards"), root=src)
        self.assertEqual(full, "2026-01-03T00:00:00Z")
        for depth, want in ((1, None), (2, None), (3, "2026-01-03T00:00:00Z")):
            dst = os.path.join(work, f"d{depth}")
            subprocess.run(["git", "clone", "-q", "--depth", str(depth), "file://" + src, dst], check=True,
                           capture_output=True, env=env)
            got = xb.first_added("t", "a", board_dir=os.path.join(dst, "boards"), root=dst)
            self.assertEqual(got, want, f"a copy of depth {depth}")

    def test_the_entry_dates_match_the_git_history(self):
        """leaderboard/explore/entered.json against the repository's history (`exploreboard.py dates --check`): a date
        read from the history is the commit date of the commit that first added the entry to its board file; a date
        `add` recorded is not after that commit. In a shallow copy without those commits (a pull request's checkout)
        nothing is compared."""
        boards = {t: xb.load(t) for t in xb.task_names()}
        dates = xb.load_dates()
        for t, board in boards.items():
            for e in board["entries"]:
                self.assertIn(e["name"], dates.get(t, {}), f"{t}: {e['name']} has no date")
        compared = [(t, e["name"]) for t, b in boards.items() for e in b["entries"] if xb.first_added(t, e["name"])]
        if not compared:
            self.skipTest("the git history does not hold the commits that added the entries (a shallow copy)")
        self.assertEqual(xb.dates_problems(boards, dates), [])


if __name__ == "__main__":
    unittest.main()
