#!/usr/bin/env python3.12
"""Tests of the exploration task `gemm` (no Lean): the oracle, the generator, the SRAM models, the declaration's
grammar, and the simulation check (check/explore.py) on the reference design and on wrong ones.

    python3.12 tests/gemm/test_gemm.py

The simulation tests need Verilator 5 and a C++ compiler and are SKIPPED without them. Each wrong design is the
reference `par` with one edit, and must be refused by the check that is there for it:
  a dropped weight sign and a wrong rounding      refused by the results
  a schedule that depends on the activations      refused by the data-independence check (its results are right)
  a read whose issue depends on the activations   refused by the data-independence check (its results are right)
  a schedule that waits on all-zero weight beats  refused by the data-independence check: its second data set is of
                                                  another kind (two identity matrices would agree)
  an output stage wrong at one shift              refused by the results of the sweep (a job per shift)
  a request one beat too long                     refused by the protocol check
  a cycle formula off by one                      refused by the cycle check
  a cycle formula wrong only at the scored job    refused by the run of the scored job
The memory timed in picoseconds (decided 2026-11-30), measured on par at (LGE, LAT) = (2, 3):
  a beat per cycle                                today's counts, also when the memory could go faster (the port)
  a beat per 1.5 and per 2.5 cycles               the counts the time model gives (pinned)
  a loader that takes beats on a fixed schedule   passes a memory as fast as the clock, refused by a slower one
  par's formula without its time terms            refused by the cycle check at a slow memory
  the same at the scored job, period < T_BEAT     refused by the run of the scored job
  a formula fitted to the checked jobs            refused at a fixed identity job (the board's FIFO term at LGE 2)
The two stores (decided 2026-12-02), on par with one edit each:
  reads in reverse vector order, writes forward   passes: any order, both stores, every point and memory timing
  a vector used without its read                  refused by the results: the store drives garbage then
  every segment written twice, a wrong word first passes: a segment holds its last write
  one segment never written                       refused at job_done: never written in the job
  job_done one cycle before the last write        refused: a write with no job in progress, a segment never written
  a read between jobs (read-ahead)                refused: a read with no job in progress
  job_ready held high through the job             passes: the environment offers a job only after job_done
  (reading the result store back, writing the activation store, a second read port: no such port exists; a design
  that declares one fails the port check, tests/checker/test_explore.py)
A point's simulations run two at a time (SVGOLF_EXPLORE_JOBS):
  par, and par with a dropped weight sign            the same record and the same refusal as one at a time
  the queue itself (no simulator)                     judged in the rules' order; after a failure the rest stopped
"""
import copy
import importlib.util
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
SVGOLF = os.path.dirname(os.path.dirname(HERE))
TASK_DIR = os.path.join(SVGOLF, "tasks", "gemm")
sys.dont_write_bytecode = True
sys.path[:0] = [os.path.join(SVGOLF, "check"), os.path.join(SVGOLF, "score")]
import explore  # noqa: E402

with open(os.path.join(TASK_DIR, "task.json")) as _fh:
    TASK = json.load(_fh)
ORACLE = explore.load_oracle(TASK_DIR, TASK)
HAVE_SIM = shutil.which("verilator") is not None and shutil.which("make") is not None
needs_sim = unittest.skipUnless(HAVE_SIM, "needs Verilator 5, make and a C++ compiler")


def load_gen():
    spec = importlib.util.spec_from_file_location("gemm_gen", os.path.join(TASK_DIR, "reference", "gen.py"))
    mod = importlib.util.module_from_spec(spec)
    sys.path.insert(0, os.path.join(TASK_DIR, "reference"))
    try:
        spec.loader.exec_module(mod)
    finally:
        sys.path.pop(0)
    return mod


def read(rel):
    with open(os.path.join(SVGOLF, rel)) as fh:
        return fh.read()


def small_task(points=1, seeds=2, timings=None, draws=0):
    """The task with a short check: the first `points` points, `seeds` seeds, two cycle shapes, the memory timings
    `timings` (None: a beat per cycle only) and `draws` drawn jobs."""
    t = copy.deepcopy(TASK)
    t["explore"]["points"] = [dict(p, seeds=seeds, netlist=False) for p in t["explore"]["points"][:points]]
    t["explore"]["cycle_shapes"] = [[0, 3], [1, 9]]
    t["explore"]["timings"] = timings or [[1000, 0, 1000]]
    t["explore"]["draws"] = {"count": draws, "work_per_entry": 1024}
    return t


FULL, PORT, SLOW15, SLOW25 = [1000, 0, 1000], [1000, 0, 400], [1000, 0, 1500], [1000, 300, 2500]
PAR_AT_23 = {  # par's six cycle shapes at (2, 3) under each timing: measured when the stores came (2026-12-02)
    "full": [33, 37, 70, 112, 262, 674], "slow15": [35, 39, 76, 114, 276, 788], "slow25": [38, 42, 85, 121, 315, 959]}


def untimed(formula):
    """A formula with its memory-time terms taken out: what it was for a memory of a beat per cycle."""
    return formula.replace("ceil_div(tlat+(e-1)*tbeat,period)", "0")


class Oracle(unittest.TestCase):
    def test_the_oracles_self_test(self):
        r = subprocess.run([sys.executable, os.path.join(TASK_DIR, "oracle.py")], capture_output=True, text=True)
        self.assertEqual((r.returncode, r.stdout.strip()), (0, "oracle self-test: ok"), r.stderr)

    def test_the_output_stage_against_exact_fractions(self):
        """`scale` is min(max(round_half_up(sum * M / 2^s) + zp, lo), hi), computed here with fractions."""
        from fractions import Fraction
        import math
        import random
        rng = random.Random(7)
        for _ in range(2000):
            acc = rng.randrange(-(1 << 43), 1 << 43) >> rng.randrange(0, 44)
            job = {"mul": rng.randrange(1 << 16), "shift": rng.randrange(64), "zp": rng.randrange(1 << 16)}
            lo = rng.randrange(1 << 16)
            job.update(lo=lo, hi=rng.randrange(lo, 1 << 16))
            exact = Fraction(acc * job["mul"], 1 << job["shift"])
            r = math.floor(exact + Fraction(1, 2)) if job["shift"] else acc * job["mul"]
            self.assertEqual(ORACLE.scale(acc, job), min(max(r + job["zp"], job["lo"]), job["hi"]))

    def test_the_sums_never_leave_44_bits_at_the_scored_size(self):
        """What the 48-bit accumulators and the reference's output stage rely on: N <= 4096 products below 2^31."""
        self.assertLess(4096 * 32768 * 65535, 1 << 43)
        self.assertEqual(max(p["params"]["LGE"] for p in TASK["explore"]["points"] + [{"params": TASK["scoring"]["params"]}]),
                         TASK["scoring"]["params"]["LGE"])
        self.assertEqual(set(TASK["scoring"]["params"]), {"LGE"})          # LAT follows from the entry's period
        self.assertEqual(TASK["scoring"]["params"]["LGE"] + ORACLE.MAX_SCALE, TASK["scoring"]["job"]["lgn"])

    def test_the_canonical_image_is_block_major_one_block_row_per_beat(self):
        n, lge = 8, 1
        W = [[r * 100 + c for c in range(n)] for r in range(n)]
        img = ORACLE.image(W, 3, lge)
        self.assertEqual(len(img), n * n // 2)
        for R in range(4):
            for C in range(4):
                for i in range(2):
                    beat = img[(R * 4 + C) * 2 + i]
                    self.assertEqual([beat & 0xFFFF, beat >> 16], W[R * 2 + i][C * 2:C * 2 + 2])

    def test_a_layout_of_block_sums_stores_exact_values_at_their_width(self):
        import random
        rng = random.Random(3)
        n, lge = 8, 1
        W = [[rng.randrange(-32768, 32768) for _ in range(n)] for _ in range(n)]
        lay = {"default": [{"level": 1, "terms": [[0, 0, 1], [1, 1, 1]], "bits": 17, "tile": 1}]}
        self.assertIsNone(ORACLE.check_layout(lay))
        img = ORACLE.image(W, 3, lge, lay)
        t, e = 4, 2
        self.assertEqual(len(img), t * t // e + (t * t + 16 * e - 1) // (16 * e))      # low plane, then one upper bit each
        up = img[t * t // e]
        for i in range(t):
            for j in range(t):
                v = W[i][j] + W[4 + i][4 + j]
                low = (img[i * 2 + j // 2] >> (16 * (j % 2))) & 0xFFFF
                bit = (up >> (i * t + j)) & 1
                self.assertEqual(((low | bit << 16) ^ 0x10000) - 0x10000, v)

    def test_a_nonidentity_weight_map_changes_the_memory_image_but_not_the_reference(self):
        W = [[1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16]]
        swapped = {"default": [{"level": 1, "terms": [[0, 1, 1]], "bits": 16, "tile": 0}]}
        self.assertIsNone(ORACLE.check_layout(swapped))
        self.assertNotEqual(ORACLE.image(W, 2, 1), ORACLE.image(W, 2, 1, swapped))
        job = {"W": W, "X": [[5, 6, 7, 8]], "mul": 1, "shift": 0, "zp": 0, "lo": 0, "hi": 65535}
        self.assertEqual(ORACLE.reference(job), [[70, 174, 278, 382]])

    def test_the_sweep_shows_every_shift_and_the_second_data_set_is_of_another_kind(self):
        pt = {"LGE": 2, "LAT": 3}
        sw = ORACLE.jobs(pt, 0, "sweep")
        self.assertEqual([j["shift"] for j in sw], list(range(64)))
        for j in sw[:55]:                       # above, every legal sum of these sizes rounds to 0
            ys = {v for vec in ORACLE.reference(j) for v in vec}
            self.assertTrue(any(j["lo"] < v < j["hi"] and v != j["zp"] for v in ys), j["tag"])
        import random
        a = ORACLE.jobs(pt, 3, rng=random.Random(1), data_rng=random.Random(2))
        b = ORACLE.jobs(pt, 3, rng=random.Random(1), data_rng=random.Random(3), data_shift=1)
        self.assertEqual([[j[f] for f in ORACLE.JOB_FIELDS] for j in a], [[j[f] for f in ORACLE.JOB_FIELDS] for j in b])
        ident = lambda j: all(j["W"][i][k] == (i == k) for i in range(len(j["W"])) for k in range(len(j["W"])))  # noqa: E731
        self.assertTrue(any(ident(j) for j in a))
        self.assertFalse(any(ident(x) and ident(y) for x, y in zip(a, b)))
        self.assertIn("sweep", TASK["explore"]["shapes"])
        scored = [p for p in TASK["explore"]["points"] if p.get("scored_job")]
        self.assertEqual([p["params"] for p in scored], [TASK["scoring"]["params"]])

    def test_the_environment_drives_garbage_on_idle_lines(self):
        tb = read("tasks/gemm/env/tb.sv")
        for line in ("if (!e_rdv) e_rdd = garbage(lfsr);", "e_xd = x_ok ? xs[x_at] : garbage(", "if (!e_jv) begin"):
            self.assertIn(line, tb)

    def test_a_malformed_layout_is_refused(self):
        for bad in ({}, {"x": []}, {"0": [{"level": 1, "terms": [[0, 0, 1]]}]},
                    {"default": [{"level": 0, "terms": [[0, 0, 0]]}]}, {"default": [{"level": 0, "terms": [[1, 0, 1]]}]},
                    {"default": [{"level": 0, "terms": [[0, 0, 2]], "bits": 32}]},
                    {"default": [{"level": 1, "terms": [[0, 1, 1], [0, 1, 1]], "bits": 32}]},
                    {"default": [{"level": 0, "terms": [[0, 0, 1]], "bits": 15}]},
                    {"default": [{"level": 0, "terms": [[0, 0, 1]], "extra": 1}]}):
            with self.subTest(bad=bad):
                self.assertIsNotNone(ORACLE.check_layout(bad))
        too_many = {"default": [{"level": 0, "terms": [[0, 0, 1]]} for _ in range(ORACLE.MAX_LAYOUT_SEGMENTS + 1)]}
        self.assertIn("segments", ORACLE.check_layout(too_many))
        # a block permutation: one block per segment, in any order (here the four quadrants of a level-1 split, in
        # reverse), is a layout; the published Strassen entries' sums and differences stay one too
        perm = {"default": [{"level": 1, "terms": [[i, j, 1]]} for i, j in ((1, 1), (1, 0), (0, 1), (0, 0))]}
        self.assertIsNone(ORACLE.check_layout(perm))


class Memory(unittest.TestCase):
    """The memory in time: the scored parameters' LAT, the small points' timings, the drawn jobs."""

    def test_the_scored_parameters_follow_the_period(self):
        for period, lat in ((1652, 25), (2119, 19), (1875, 22), (1000, 40), (40, 1000)):
            self.assertEqual(explore.scored_params(TASK, period), {"LGE": 7, "LAT": lat})
        with self.assertRaises(ValueError):
            explore.scored_params(TASK, 39)                                     # LAT 1026: outside 1..1024
        self.assertEqual(explore.lat_range(TASK), (1, 1024))
        self.assertEqual(explore.scored_memory(TASK, 1652), {"period": 1652, "tlat": 40000, "tbeat": 1875})
        self.assertEqual(explore.notional_period(TASK), 1875)

    def test_every_point_has_its_timings_and_the_scored_one_is_keyed_on_lge(self):
        for pt in TASK["explore"]["points"]:
            params, timings, seedpt = explore.point_setup(TASK, pt, 1652)
            if pt.get("memory") == "scored":
                self.assertEqual((params, seedpt), ({"LGE": 7, "LAT": 25}, {"LGE": 7}))
                self.assertEqual(timings, [{"period": 1652, "tlat": 40000, "tbeat": 1875}])
            else:
                self.assertEqual(seedpt, params)
                self.assertEqual(len(timings), 4)
                self.assertTrue(all(explore.memory_lat(m) == params["LAT"] for m in timings))
        self.assertEqual(explore.points_at(TASK, 2119)[-1], {"LGE": 7, "LAT": 19})
        self.assertIn({"LGE": 4, "LAT": 5}, explore.points_at(TASK, 2119))

    def test_the_drawn_jobs_come_from_the_salt_within_the_bounds(self):
        cfg = dict(explore.config(TASK), _depth=(1 << 19, 1 << 14))
        pt = TASK["explore"]["points"][0]
        point, timings, seedpt = explore.point_setup(TASK, pt, 2000)
        old = os.environ.get(explore.SALT_ENV)
        try:
            os.environ[explore.SALT_ENV] = "a"
            a = explore.draws(TASK, point, cfg, pt, timings, seedpt)
            self.assertEqual(a, explore.draws(TASK, point, cfg, pt, timings, seedpt))
            os.environ[explore.SALT_ENV] = "b"
            b = explore.draws(TASK, point, cfg, pt, timings, seedpt)
        finally:
            if old is None:
                os.environ.pop(explore.SALT_ENV, None)
            else:
                os.environ[explore.SALT_ENV] = old
        self.assertNotEqual(a, b)
        work = TASK["explore"]["draws"]["work_per_entry"] << point["LGE"]
        for lgn, batch, mem in a + b:
            q = lgn - point["LGE"]
            self.assertTrue(0 <= q <= 5 and 1 <= batch and batch << (2 * q) <= max(work, 1 << (2 * q)))
            self.assertLessEqual(batch << q, min(1 << 14, ORACLE.STORE_SEGS))   # one job's activations: the two runs
            #                                                                    of an identity job share them
            self.assertIn(mem, timings)
        lge4 = next(p for p in TASK["explore"]["points"] if p["params"]["LGE"] == 4)
        p4, t4, s4 = explore.point_setup(TASK, lge4, 2000)
        fixed = explore.draws(TASK, p4, dict(cfg, _depth=(1 << 19, 1 << 16)), lge4, t4, s4)[:2]
        self.assertEqual([(lgn, batch) for lgn, batch, _ in fixed], [(9, 512), (8, 300)])


class Declaration(unittest.TestCase):
    def test_the_formula_grammar(self):
        f = explore._formula_fn("(batch//(2*e))*max(n, lat+1) + min(batch%(2*e), 1) + ceil_div(n, e) - -1")
        self.assertEqual(f(16, 9, 4, 3), 1 * 16 + 1 + 4 + 1)
        for bad in ("__import__('os')", "n ** 2", "n / 2", "x + 1", "max(n)", "n if e else 1", "ceil_div(n, 0)",
                    "[n][0]", "n.real", "lambda: 1", "min(n, e, key=abs)", "1.5 * n", "True"):
            with self.subTest(bad=bad), self.assertRaises((ValueError, SyntaxError)):
                explore._formula_fn(bad)(8, 8, 8, 8)
        g = explore._formula_fn("ceil_div(tlat+(e-1)*tbeat,period)+lat")
        self.assertEqual(g(16, 1, 4, 3, 1000, 2700, 1500), 8 + 3)          # ceil(7200 / 1000) + 3
        self.assertEqual(explore.cycles_at({"cycles": "lat"}, {"LGE": 7, "LAT": 25}, 12, 1,
                                           explore.scored_memory(TASK, 1652)), 25)
        explore._formula_fn("max(" + ",".join(["n"] * 1998) + ")")          # 4,000 characters
        with self.assertRaises(ValueError):
            explore._formula_fn("max(" + ",".join(["n"] * 1999) + ")")
        with self.assertRaises(ValueError):
            explore._formula_fn("n+" * 1500 + "n")                              # nested too deep: refused, no crash

    def test_the_declaration_file(self):
        with tempfile.TemporaryDirectory() as d:
            def decl(obj):
                p = os.path.join(d, "x.json")
                with open(p, "w") as fh:
                    json.dump(obj, fh)
                return explore.load_declare(p, ORACLE)
            self.assertEqual(decl({"cycles": "n", "layout": None}),
                             ({"cycles": "n", "layout": None, "period_ps": None, "abc_script": None}, None))
            self.assertIn("cycle formula", decl({"cycles": "n**2"})[1])
            self.assertIn("layout", decl({"cycles": "n", "layout": {"9": []}})[1])
            # coefficients outside the declared {-1,+1} set are refused before image generation
            self.assertIn("coefficient in {-1, +1}",
                          decl({"cycles": "n", "layout": {"default": [{"level": 0, "terms": [[0, 0, 2]], "bits": 16}]}})[1])
            self.assertIn("keys", decl({"cycles": "n", "speed": 1})[1])
            self.assertEqual(decl({"cycles": "n", "layout": None, "period_ps": 2500})[0]["period_ps"], 2500)
            self.assertIsNone(decl({"cycles": "n", "layout": None})[0]["period_ps"])           # optional
            for bad in (0, -5, 2.5, "2500", True, 10 ** 7):
                self.assertIn("period_ps", decl({"cycles": "n", "period_ps": bad})[1])
            # an entry's own ABC script (2026-12-02): optional, checked before anything runs, kept canonical
            self.assertIsNone(decl({"cycles": "n", "abc_script": None})[0]["abc_script"])
            self.assertEqual(decl({"cycles": "n", "abc_script": "strash;dc2;&get -n"})[0]["abc_script"],
                             "strash; dc2; &get -n")
            for bad, word in (("strash; zeropo -N 0; &get -n", "`zeropo`"), ("strash; source f; &get -n", "`source`"),
                              ("strash; &get -n x.aig", "'.'"), (["strash"], "a string"), ("strash; dc2", "ends")):
                self.assertIn(word, decl({"cycles": "n", "abc_script": bad})[1])
                self.assertIn("the declared ABC script (abc_script)", decl({"cycles": "n", "abc_script": bad})[1])
        self.assertEqual(explore.load_declare(None, ORACLE),
                         ({"cycles": None, "layout": None, "abc_script": None}, None))
        self.assertIsNone(explore.load_declare(None, ORACLE)[0].get("period_ps"))

    def test_a_port_width_may_use_a_power_of_two(self):
        self.assertEqual(explore.width_at("16*2**LGE", {"LGE": 7}), 2048)
        self.assertEqual(explore.width_at("(N+1)*2", {"N": 3}), 8)
        for bad in ("3**LGE", "LGE/2", "len(LGE)"):
            with self.subTest(bad=bad), self.assertRaises(explore.InfraError):
                explore.width_at(bad, {"LGE": 2})


class Files(unittest.TestCase):
    def test_the_reference_files_are_the_generators(self):
        r = subprocess.run([sys.executable, os.path.join(TASK_DIR, "reference", "gen.py"), "--check"],
                           capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stderr)

    def test_the_tasks_composed_version_is_the_scores(self):
        """task.json `scoring.version` is score/hier.py's VERSION: the board marks an entry made under another as
        checked under an earlier composition (leaderboard/exploreboard.py `stale_reason`)."""
        with open(os.path.join(TASK_DIR, "task.json")) as fh:
            version = json.load(fh)["scoring"]["version"]
        with open(os.path.join(SVGOLF, "score", "hier.py")) as fh:
            self.assertIn(f'VERSION = "{version}"', fh.read())

    def test_the_sram_models_are_the_catalogues(self):
        self.assertEqual(read("tasks/gemm/env/sram_asap7.sv"), explore.sram_models("sim"))
        table = explore.sram_table()
        self.assertEqual(len(table["blocks"]), 36)
        self.assertEqual({(b["words"], b["addr_bits"]) for b in table["blocks"]}, {(256, 8), (512, 9), (1024, 10)})
        for b in table["blocks"]:
            self.assertEqual(1 << b["addr_bits"], b["words"])
            self.assertIn(f"module {b['name']} (", explore.sram_models("blackbox"))
        self.assertIn("The OpenROAD Project", read("score/sram_asap7.LICENSE"))

    def test_every_entry_of_the_task_is_a_design_and_its_declaration(self):
        for e in TASK["entries"]:
            with self.subTest(entry=e["sv"]):
                self.assertTrue(os.path.isfile(os.path.join(TASK_DIR, e["sv"])))
                declare, why = explore.load_declare(os.path.join(TASK_DIR, e["declare"]), ORACLE)
                self.assertIsNone(why)
                self.assertIsNotNone(declare["cycles"])
                job, sp = TASK["scoring"]["job"], explore.scored_params(TASK, 2000)
                # no design is faster than its streams: the activation beats in, then the result beats out
                self.assertGreater(explore.cycles_at(declare, sp, job["lgn"], job["batch"],
                                                     explore.scored_memory(TASK, 2000)),
                                   2 * (job["batch"] << (job["lgn"] - sp["LGE"])))

    def test_the_rules_show_the_task_jsons_ports(self):
        """The rules' interface (RULES.md, since 2026-12-02 the task's complete rules): the package file verbatim (its
        field order is the bit layout), then the module, each port of task.json with its type or width, in the same
        order per direction; each struct's width in task.json is the sum of its fields' (decided 2026-12-02). The
        README's interface at a glance names every port in its table's direction column, each once."""
        import re
        readme, rules = read("tasks/gemm/README.md"), read("tasks/gemm/RULES.md")
        pkg = read(os.path.join("tasks", "gemm", TASK["package"]))
        self.assertIn("```systemverilog\n" + pkg + "```", rules)
        block = re.search(r"```systemverilog\n(module gemm .*?\);)\n```", rules, re.S).group(1)
        got = {"input": [], "output": []}
        for d, typ, names in re.findall(r"^\s*(input|output)\s+(gemm_pkg::\w+|logic(?:\s*\[[^\]]+\])?)\s+([\w, ]+?),?\s*(?://.*)?$",
                                        block, re.M):
            got[d] += [(n.strip(), typ) for n in names.split(",") if n.strip()]
        for d, key in (("input", "inputs"), ("output", "outputs")):
            self.assertEqual([n for n, _ in got[d]], [p["name"] for p in TASK["ports"][key]])
            for (n, typ), p in zip(got[d], TASK["ports"][key]):
                self.assertEqual(typ if typ.startswith("gemm_pkg::") else None, p.get("type"), n)
        widths = {}
        for name, body in re.findall(r"typedef struct packed \{(.*?)\}\s*(\w+);", pkg, re.S)[:0] or \
                [(m.group(2), m.group(1)) for m in re.finditer(r"typedef struct packed \{(.*?)\}\s*(\w+);", pkg, re.S)]:
            widths[name] = sum((int(a) - int(b) + 1) * len([x for x in names.split(",") if x.strip()])
                               for a, b, names in re.findall(r"logic \[(\d+):(\d+)\]\s+([\w, ]+);", body))
        self.assertEqual(widths, {"job_t": 90, "burst_t": 56, "seg_t": 21})
        for p in TASK["ports"]["inputs"] + TASK["ports"]["outputs"]:
            if "type" in p:
                self.assertEqual(int(p["width"]), widths[p["type"].split("::")[1]], p["name"])
        self.assertIn("exploration, unproved entries", readme)
        glance = readme[readme.index("\n## The interface\n"):readme.index("\n## Scoring\n")]
        named = [n for row in re.findall(r"^\| [^|]+ \| ([^|]+) \|", glance, re.M)[1:]
                 for n in re.findall(r"`(\w+)`", row)]
        types = {p["type"].split("::")[1] for p in TASK["ports"]["inputs"] + TASK["ports"]["outputs"] if "type" in p}
        self.assertEqual(sorted(n for n in named if n not in types),
                         sorted(p["name"] for p in TASK["ports"]["inputs"] + TASK["ports"]["outputs"]))

    def test_the_stores_hold_the_scored_job_and_bound_the_drawn_jobs(self):
        self.assertEqual(ORACLE.STORE_SEGS, TASK["scoring"]["job"]["batch"] << (TASK["scoring"]["job"]["lgn"]
                                                                              - TASK["scoring"]["params"]["LGE"]))
        pt = TASK["explore"]["points"][1]                                 # (2, 1): a point of the largest batches
        point, timings, seedpt = explore.point_setup(TASK, pt, 2000)
        cfg = dict(explore.config(TASK), _depth=(1 << 19, 1 << 30), _store=1 << 10, draws={"count": 40, "work": 1 << 30})
        for lgn, batch, _ in explore.draws(TASK, point, cfg, dict(pt, identity_shapes=[]), timings, seedpt):
            self.assertLessEqual(batch << (lgn - point["LGE"]), 1 << 10)


@needs_sim
class Simulation(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.work = tempfile.mkdtemp(prefix="svgolf-gemm-test-")
        cls.par = read("tasks/gemm/reference/par.sv")
        cls.declare, why = explore.load_declare(os.path.join(TASK_DIR, "reference", "par.json"), ORACLE)
        assert why is None, why

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.work, ignore_errors=True)

    def check(self, name, text, declare=None, task=None, period=None):
        d = os.path.join(self.work, name)
        os.makedirs(d)
        sv = os.path.join(d, "design.sv")
        with open(sv, "w") as fh:
            fh.write(text)
        return explore.run(TASK_DIR, task or small_task(), sv, declare or self.declare, d, period=period)

    def cycles_at_23(self, name, text, timings, declare=None):
        """par-like `text` at (2, 3): the six task cycle shapes under `timings`, nominal pace (no pauses)."""
        d = os.path.join(self.work, name)
        os.makedirs(d)
        sv = os.path.join(d, "design.sv")
        with open(sv, "w") as fh:
            fh.write(text)
        sram = os.path.join(d, "sram.sv")
        with open(sram, "w") as fh:
            fh.write(explore.sram_models("sim"))
        point = {"LGE": 2, "LAT": 3}
        cfg = dict(explore.config(TASK), _depth=(1 << 16, 1 << 14))
        exe, why = explore.build(d, "b", point, [sv, sram], os.path.join(TASK_DIR, "env", "tb.sv"),
                                 (1 << 16, 1 << 14, 4096), package=explore.package_path(TASK_DIR, TASK))
        self.assertIsNotNone(exe, why)
        mems = [{"period": p, "tlat": p * 3 - s, "tbeat": t} for p, s, t in timings]
        return explore.cycles_runs(TASK, point, exe, ORACLE, declare or {"cycles": None, "layout": None}, cfg, d, "c",
                                   timings=mems)

    def edit(self, old, new):
        self.assertEqual(self.par.count(old), 1, old)
        return self.par.replace(old, new)

    def refused(self, name, text, declare=None):
        with self.assertRaises(explore.Reject) as cm:
            self.check(name, text, declare)
        return cm.exception.msg

    def test_par_passes_at_two_points(self):
        rec = self.check("par", self.par, task=small_task(points=2, seeds=3))
        self.assertEqual([p["params"] for p in rec["points"]], [{"LGE": 2, "LAT": 3}, {"LGE": 2, "LAT": 1}])
        for p in rec["points"]:
            self.assertTrue(p["results"]["independence"])
            self.assertEqual(len(p["results"]["seeds"]), 3)
            for row in p["cycles"]:
                self.assertEqual(row["declared"], row["measured"][-1])
            self.assertIn("skipped", p.get("netlist", {"skipped": 1}))

    def test_a_wrong_declared_weight_map_is_refused_by_the_results(self):
        wrong = copy.deepcopy(self.declare)
        wrong["layout"] = {
            "default": [{"level": 0, "terms": [[0, 0, 1]], "bits": 16, "tile": 0}],
            "1": [
                {"level": 1, "terms": [[0, 1, 1]], "bits": 16, "tile": 0},
                {"level": 1, "terms": [[1, 0, 1]], "bits": 16, "tile": 0},
                {"level": 1, "terms": [[0, 0, 1]], "bits": 16, "tile": 0},
                {"level": 1, "terms": [[1, 1, 1]], "bits": 16, "tile": 0},
            ],
        }
        msg = self.refused("wrong-layout", self.par, wrong,)
        self.assertIn("the reference is", msg)

    def test_a_dropped_weight_sign_is_refused_by_the_results(self):
        msg = self.refused("sign", self.edit("$signed(w_act) * $signed({1'b0, x_in})",
                                             "$signed({1'b0, w_act[14:0]}) * $signed({1'b0, x_in})"))
        self.assertIn("the reference is", msg)

    def test_rounding_down_is_refused_by_the_results(self):
        msg = self.refused("round", self.edit("($signed({q20[19], q20}) + 21'sd1) >>> 1", "($signed({q20[19], q20})) >>> 1"))
        self.assertIn("the reference is", msg)

    START = "assign start_pass = (ms == M_TILE) & sh_full & ~x_rd;"
    DECL = "  logic        start_pass, rd_take;"

    def held_once(self, cond):
        """par whose pass waits one cycle more when `cond` holds in the cycle it could start (`zdel`: once)."""
        text = self.edit(self.START, self.START[:-1] + f" & (zdel | ~({cond}));")
        self.assertEqual(text.count(self.DECL), 1)
        text = text.replace(self.DECL, "  logic        start_pass, rd_take, zdel;")
        self.assertEqual(text.count("    if (rd_take) wbeat <= rd_data;\n"), 1)
        return text.replace("    if (rd_take) wbeat <= rd_data;\n", "    if (rd_take) wbeat <= rd_data;\n"
                            "    zdel <= (ms == M_TILE) & sh_full & ~x_rd & ~start_pass;\n")

    def test_a_schedule_that_reads_the_data_is_refused_by_the_independence_check(self):
        """A pass waits a cycle when the last activation read (its data in this cycle) has bit 0 set."""
        msg = self.refused("datadep", self.held_once("x_data[0]"))
        self.assertIn("the schedule depends on the data", msg)

    def test_a_read_that_depends_on_the_activations_is_refused_by_the_independence_check(self):
        """One more read of the activation store, inside the job, when the data of the last read has bit 0 set:
        the reads are the schedule too (decided 2026-12-02)."""
        old = "        M_TILE: begin\n          if (start_pass) begin"
        text = self.edit(old, "        M_TILE: begin\n          if (~start_pass & ~x_rd & x_data[0]) begin\n"
                              "            x_rd   <= 1'b1;\n            x_addr <= {vbase, cc};\n          end\n"
                              "          if (start_pass) begin")
        msg = self.refused("readdep", text)
        self.assertIn("the schedule depends on the data", msg)

    def test_a_schedule_keyed_on_zero_weight_beats_is_refused_by_the_independence_check(self):
        """One more cycle before a pass when the tile's last beat is all zero. Two identity matrices agree on those
        beats; the second data set is of another kind, so the two runs part."""
        msg = self.refused("zeroskip", self.held_once("wbeat == '0"))
        self.assertIn("the schedule depends on the data", msg)

    def test_an_output_stage_wrong_at_one_shift_is_refused_by_the_sweep(self):
        text = self.edit("assign q = $signed({p, 1'b0}) >>> shift;",
                         "assign q = $signed({p, 1'b0}) >>> ((shift == 6'd17) ? 6'd16 : shift);")
        t = small_task(seeds=1)
        t["explore"]["shapes"] = ["sweep"]
        with self.assertRaises(explore.Reject) as cm:
            self.check("shift17", text, task=t)
        self.assertIn("-s17", cm.exception.msg)
        self.assertIn("the reference is", cm.exception.msg)

    def scored_task(self):
        """The short task with its first point marked `scored_job`, the job a small one (N = 32, 9 vectors)."""
        t = small_task(seeds=1)
        t["explore"]["points"][0]["scored_job"] = {"lgn": 5, "batch": 9}
        return t

    def test_the_scored_jobs_run_measures_the_declared_cycles(self):
        rec = self.check("scored", self.par, task=self.scored_task())
        row = rec["points"][0]["scored_job"]
        self.assertEqual((row["lgn"], row["batch"], row["weights"]), (5, 9, "identity"))
        self.assertEqual(row["measured"], [row["declared"]])
        self.assertEqual(row["declared"], explore.cycles_at(self.declare, {"LGE": 2, "LAT": 3}, 5, 9))
        d = os.path.join(self.work, "noscored")
        os.makedirs(d)
        sv = os.path.join(d, "design.sv")
        with open(sv, "w") as fh:
            fh.write(self.par)
        rec = explore.run(TASK_DIR, self.scored_task(), sv, self.declare, d, scored_job=False)
        self.assertIn("skipped", rec["points"][0]["scored_job"])

    def test_a_formula_wrong_only_at_the_scored_job_is_refused_by_its_run(self):
        """Right at every simulated cycle point (n = 4 and 8), 7 cycles short at the job the score is about."""
        wrong = dict(self.declare, cycles="(" + self.declare["cycles"] + ")-7*(n//32)")
        with self.assertRaises(explore.Reject) as cm:
            self.check("scoredformula", self.par, wrong, task=self.scored_task())
        self.assertIn("at the scored job", cm.exception.msg)
        self.assertIn("the simulation of that job measures", cm.exception.msg)

    def test_a_request_past_the_image_is_refused(self):
        msg = self.refused("request", self.edit("rq.len   <= 24'(E);", "rq.len   <= 24'(E + 1);"))
        self.assertTrue("leaves" in msg or "timeout" in msg, msg)

    def test_a_cycle_formula_off_by_one_is_refused_by_the_cycle_check(self):
        msg = self.refused("cycles", self.par, dict(self.declare, cycles=self.declare["cycles"] + "+1"))
        self.assertIn("the declared cycle formula gives", msg)

    def test_the_memory_in_time_at_a_small_point(self):
        """A beat per cycle gives today's counts (and the port caps a faster memory); a slower memory gives the counts
        the time model gives, which par's declaration states."""
        rows = self.cycles_at_23("timed", self.par, [FULL, PORT, SLOW15, SLOW25], self.declare)
        got = [r["measured"][-1] for r in rows]
        self.assertEqual(got, PAR_AT_23["full"] * 2 + PAR_AT_23["slow15"] + PAR_AT_23["slow25"])
        self.assertTrue(all(r["declared"] == r["measured"][-1] for r in rows))

    def test_a_formula_for_a_memory_as_fast_as_the_clock_is_refused(self):
        old = dict(self.declare, cycles=untimed(self.declare["cycles"]))
        self.assertNotEqual(old["cycles"], self.declare["cycles"])
        self.cycles_at_23("untimed_full", self.par, [FULL], old)          # right while the memory gives a beat a cycle
        with self.assertRaises(explore.Reject) as cm:
            self.cycles_at_23("untimed_slow", self.par, [SLOW15], old)
        self.assertIn("the declared cycle formula gives 33", cm.exception.msg)
        self.assertIn("measures 35", cm.exception.msg)

    def test_a_loader_that_only_works_at_the_clocks_rate_is_refused(self):
        """After a burst's first beat this loader takes a beat in every cycle it is ready, valid or not: right while the
        memory delivers a beat per cycle, wrong as soon as it is slower than the clock."""
        text = self.edit("          if (rd_take) begin\n            ld[li[LGE-1:0]] <= 1'b1;",
                         "          if (rd_take | ((li != '0) & rd_ready)) begin\n            ld[li[LGE-1:0]] <= 1'b1;")
        text = text.replace("    if (rd_take) wbeat <= rd_data;\n",
                            "    if (rd_take | ((ls == L_RX) & (li != '0) & rd_ready)) wbeat <= rd_data;\n")
        rows = self.cycles_at_23("fixed_full", text, [FULL])
        self.assertEqual([r["measured"][-1] for r in rows], PAR_AT_23["full"])
        with self.assertRaises(explore.Reject) as cm:
            self.cycles_at_23("fixed_slow", text, [SLOW15])
        self.assertTrue(any(w in cm.exception.msg for w in ("the reference is", "timeout", "never written",
                                                            "no job_done")), cm.exception.msg)

    def test_the_scored_job_at_a_period_below_tbeat_needs_the_time_terms(self):
        """A point marked `memory: scored` at LGE 2, the job N = 32 with 9 vectors, run at 1,000 ps (LAT = 40,
        a beat per 1.875 cycles): par's formula holds; without its time terms it is refused at the scored job."""
        t = small_task(seeds=1)
        t["explore"]["points"] = [{"params": {"LGE": 2}, "memory": "scored", "seeds": 1, "netlist": False,
                                   "cycle_shapes": [[0, 3]], "scored_job": {"lgn": 5, "batch": 9}}]
        t["scoring"]["params"] = {"LGE": 2}
        rec = self.check("scored_time", self.par, task=t, period=1000)
        self.assertEqual(rec["points"][0]["params"], {"LGE": 2, "LAT": 40})
        row = rec["points"][0]["scored_job"]
        self.assertEqual(row["measured"], [row["declared"]])
        with self.assertRaises(explore.Reject) as cm:                    # the memory below the clock shows at once
            self.check("scored_untimed", self.par, dict(self.declare, cycles=untimed(self.declare["cycles"])), task=t,
                       period=1000)
        self.assertIn("the declared cycle formula gives", cm.exception.msg)
        self.assertIn("1875 ps a beat, clock 1000 ps", cm.exception.msg)

    def test_a_formula_fitted_to_the_checked_jobs_is_refused_at_an_identity_job(self):
        """The board's FIFO term (fires only at N = 32E and batch >= 32E) added to par's formula: right at every
        checked shape, wrong at a fixed identity job of N = 32E and 128 vectors at LGE 2."""
        fitted = dict(self.declare, cycles=self.declare["cycles"] + "+15872*min(1,max(0,(n//e)-31))*min(1,max(0,(batch//(2*e))-15))")
        t = small_task(seeds=1)
        self.check("fitted_ok", self.par, fitted, task=t)                 # the fixed shapes cannot see it
        t["explore"]["points"][0]["identity_shapes"] = [[5, 128]]
        with self.assertRaises(explore.Reject) as cm:
            self.check("fitted", self.par, fitted, task=t)
        self.assertIn("a fixed identity job", cm.exception.msg)
        self.assertIn("every legal job", cm.exception.msg)

    def test_a_vector_index_cut_to_12_bits_is_refused_at_a_batch_above_4096(self):
        """par with its result's vector index cut to 12 bits: right at every batch up to the scored job's 4,096, wrong
        at the fixed identity job of 4,097 vectors that the point (2, 1) runs (decided 2026-12-01)."""
        cut = self.edit("  assign y_addr = t_tag[5*21 +: 21];",
                        "  assign y_addr = {4'b0, t_tag[5*21+5 +: 12], t_tag[5*21 +: 5]};")
        t = small_task(seeds=1)
        self.check("cut12_ok", cut, task=t)                               # the job lists cannot see it
        t["explore"]["points"][0]["identity_shapes"] = [[0, 4097]]
        with self.assertRaises(explore.Reject) as cm:
            self.check("cut12", cut, task=t)
        self.assertIn("a fixed identity job", cm.exception.msg)
        self.assertIn("batch 4097", cm.exception.msg)
        self.check("par_4097", self.par, task=t)                          # par holds there
        big = TASK["explore"]["points"][1]
        self.assertEqual((big["params"], big["identity_shapes"]), ({"LGE": 2, "LAT": 1}, [[0, 4097], [0, 65535]]))

    def test_an_output_stage_blind_to_its_top_bits_is_refused_by_the_boundary_rows(self):
        """par with its fit test reading q[54:19] instead of q[60:19] (the top six bits of sum*M ignored): wrong only
        where those bits are set and every lower one is quiet, which the boundary rows reach at LGE 4 (a row's sum
        2^39 at M = 2^15: sum*M = 2^54, every lower bit zero); par holds there (decided 2026-12-01)."""
        blind = self.edit("    fit   <= (q[60:19] == {42{q[19]}});", "    fit   <= (q[54:19] == {36{q[19]}});")
        p4 = dict(next(p for p in TASK["explore"]["points"] if p["params"] == {"LGE": 4, "LAT": 5}), seeds=1,
                  netlist=False, identity_shapes=[])
        t = small_task(seeds=1)
        t["explore"]["points"] = [p4]
        self.assertEqual(p4["boundary"], [5])
        with self.assertRaises(explore.Reject) as cm:
            self.check("blind", blind, task=t)
        self.assertIn("the boundary rows at N = 512", cm.exception.msg)
        rec = self.check("par_boundary", self.par, task=t)
        self.assertEqual([len(r["jobs"]) for r in rec["points"][0]["boundary"]], [7])

    def test_drawn_jobs_run_and_hold_for_par(self):
        rec = self.check("draws", self.par, task=small_task(seeds=1, timings=[FULL, SLOW15], draws=3))
        rows = rec["points"][0]["draws"]
        self.assertEqual(len(rows), 3)
        self.assertTrue(all(r["drawn"] and r["measured"] == [r["declared"]] for r in rows))

    STALL = ("          if ((tiles != 11'd0) & ~sh_full & ~start_pass & (ms != M_IDLE)\n"
             "              & (wave <= 16'((LAT > 2 ? LAT : 2) + 1))) begin\n")

    def at_32(self, hold=None):
        """The short task at its third point only, (LGE, LAT) = (3, 2), one seed, a beat a cycle and a beat per 1.5
        cycles; the task's hold bound, or `hold`."""
        t = small_task(points=3, seeds=1, timings=[FULL, SLOW15])
        t["explore"]["points"] = t["explore"]["points"][2:]
        if hold is not None:
            t["explore"]["hold_beats"] = hold
        return t

    def test_the_memory_buffers_nothing_a_loader_that_stalls_is_refused(self):
        """Decided 2026-12-01. par's loader as it was before the rule requests a tile as soon as the shadow registers
        are free, then holds rd_ready low until the swap has crossed the array: the memory's beats fall due meanwhile.
        At (3, 2) that is more than the bound of 2: refused, naming the error. Without a bound (0) the same run passes
        and reports the count. par, which requests later instead, passes and holds at most 2."""
        self.assertEqual(explore.hold_bound(TASK), 2)
        stall = self.edit(self.STALL, "          if ((tiles != 11'd0) & ~sh_full & ~start_pass & (ms != M_IDLE)) begin\n")
        with self.assertRaises(explore.Reject) as cm:
            self.check("stall", stall, {"cycles": None, "layout": None}, task=self.at_32())
        self.assertIn("hold bound: the design left 3 memory beats due and not taken (the memory holds 2: it buffers "
                      "nothing)", cm.exception.msg)
        rec = self.check("stall_measured", stall, {"cycles": None, "layout": None}, task=self.at_32(hold=0))
        self.assertEqual(rec["hold_beats"], 0)
        self.assertGreater(rec["held_max"], 2)
        rec = self.check("late", self.par, task=self.at_32())
        self.assertEqual(rec["hold_beats"], 2)
        self.assertLessEqual(rec["held_max"], 2)
        self.assertTrue(all(r["declared"] == r["measured"][-1] for r in rec["points"][0]["cycles"]))

    def test_par_holds_at_most_the_bound_at_every_point_and_at_the_scored_one(self):
        """The reference obeys every rule first (2026-12-01: par itself left beats waiting until the rule was
        enforced). par at every point of the task, the scored one at par's period on the board: one seed of its result
        shapes, its boundary rows and its cycle shapes under every memory timing, never more than the task's hold bound
        (above it a run is refused); the counts are recorded per point."""
        with open(os.path.join(SVGOLF, "leaderboard", "explore", "gemm.json")) as fh:
            period = next(e for e in json.load(fh)["entries"] if e.get("par"))["score"]["period_ps"]
        t = copy.deepcopy(TASK)
        t["explore"]["points"] = [dict(p, seeds=1, netlist=False, scored_job=False) for p in t["explore"]["points"]]
        t["explore"]["draws"] = dict(t["explore"]["draws"], count=0)
        rec = self.check("par_hold", self.par, task=t, period=period)
        self.assertEqual(len(rec["points"]), len(TASK["explore"]["points"]))
        self.assertEqual(rec["points"][-1]["params"], explore.scored_params(TASK, period))
        for p in rec["points"]:
            with self.subTest(point=p["params"]):
                self.assertIsNotNone(p["held_max"])
                self.assertLessEqual(p["held_max"], explore.hold_bound(TASK))

    # ---- the two stores (decided 2026-12-02)
    NOCYC = {"cycles": None, "layout": None}

    def test_reads_and_writes_in_any_order_pass(self):
        """par reading each pass's vectors in reverse order (the accumulator at address a holds vector c-1-a) and
        reading them out from the top address down, so that its writes go forward: right in both stores' any order."""
        t = self.par
        for old, new in (("            x_addr  <= {vbase, cc};", "            x_addr  <= {vbase + 16'(cnt) - 16'd1, cc};"),
                         ("          x_addr <= {vbase + 16'(rv), cc};",
                          "          x_addr <= {vbase + 16'(cnt) - 16'd1 - 16'(rv), cc};"),
                         ("          r_v   <= rv[VW-1:0];", "          r_v   <= VW'(cnt - 1'b1 - rv);")):
            self.assertEqual(t.count(old), 1, old)
            t = t.replace(old, new)
        self.check("order", t, self.NOCYC, task=small_task(points=4, seeds=2, timings=[FULL, SLOW15, SLOW25,
                                                                                       [1652, 100, 1875]]))

    def test_data_used_without_a_read_is_wrong(self):
        """The activation store's output is defined only in the cycle after a read: par that skips the read of each
        pass's second vector (its address still set) computes with the garbage the store drives instead."""
        msg = self.refused("noread", self.edit("          x_rd   <= 1'b1;\n          x_addr <= {vbase + 16'(rv), cc};",
                                               "          x_rd   <= (rv != (VW+1)'(1));\n"
                                               "          x_addr <= {vbase + 16'(rv), cc};"), self.NOCYC)
        self.assertTrue("the reference is" in msg or "SRAM-RULE" in msg, msg)

    def twice(self):
        """par whose read-out issues a segment every other cycle and writes each segment twice: in the cycle before
        its value leaves the output stage the inverted word, then the value."""
        t = self.par
        for old, new in (("        M_RO: begin                                  // the result store never refuses a write: one a cycle\n",
                          "        M_RO: if (~r_rd) begin\n"),
                         ("  assign y_wr   = t_valid[5];\n  assign y_addr = t_tag[5*21 +: 21];\n  assign y_data = ya;\n",
                          "  assign y_wr   = t_valid[5] | t_valid[4];\n"
                          "  assign y_addr = t_valid[4] ? t_tag[4*21 +: 21] : t_tag[5*21 +: 21];\n"
                          "  assign y_data = t_valid[4] ? ~ya : ya;\n")):
            self.assertEqual(t.count(old), 1, old)
            t = t.replace(old, new)
        return t

    def test_a_segment_holds_its_last_write(self):
        self.check("twice", self.twice(), self.NOCYC)

    def test_a_segment_never_written_is_refused_at_job_done(self):
        msg = self.refused("skip", self.edit("  assign y_wr   = t_valid[5];",
                                             "  assign y_wr   = t_valid[5] & (t_tag[5*21 +: 21] != 21'd1);"), self.NOCYC)
        self.assertIn("were never written in the job (first: vector 0, segment 1)", msg)

    def test_a_job_done_before_the_last_write_is_refused(self):
        """job_done in the cycle before the job's last write (the read-out pipeline's last two stages not yet empty):
        that write comes with no job in progress, and at job_done its segment was not written."""
        msg = self.refused("early", self.edit("          if (~r_rd & (t_valid == 6'd0)) begin",
                                              "          if (~r_rd & (t_valid[2:0] == 3'd0)) begin"), self.NOCYC)
        self.assertIn("with no job in progress (after the job's job_done)", msg)
        self.check("on_time", self.edit("          if (~r_rd & (t_valid == 6'd0)) begin",       # in the write's cycle
                                        "          if (~r_rd & (t_valid[3:0] == 4'd0)) begin"), self.NOCYC)

    def test_a_read_between_jobs_is_refused(self):
        """Read-ahead across the job boundary: a read of the activation store while no job is in progress (the next
        job's activations are not there yet: the store holds a job's only while it is in progress)."""
        msg = self.refused("ahead", self.edit("          end else\n            job_ready <= 1'b1;\n",
                                              "          end else begin\n            job_ready <= 1'b1;\n"
                                              "            x_rd      <= 1'b1;\n            x_addr    <= '0;\n"
                                              "          end\n"), self.NOCYC)
        self.assertIn("read the activation store (vector 0, segment 0) with no job in progress", msg)

    def test_the_environment_offers_a_job_only_after_job_done(self):
        """par with job_ready high through the whole job: had the environment offered the next job before job_done,
        par would take it as a transfer outside M_IDLE and lose it (the run would time out); it passes."""
        text = self.edit("          if (job_valid & job_ready) begin\n            job_ready <= 1'b0;",
                         "          if (job_valid & job_ready) begin\n            job_ready <= 1'b1;")
        self.check("readyhigh", text)

    def test_without_a_formula_the_check_reports_the_measured_cycles(self):
        rec = self.check("nocycles", self.par, {"cycles": None, "layout": None})
        self.assertTrue(all("declared" not in row and row["measured"] for row in rec["points"][0]["cycles"]))

    # ---- a point's simulations two at a time (SVGOLF_EXPLORE_JOBS, default 2), judged in the rules' order
    def test_two_at_a_time_give_the_record_and_the_refusal_of_one_at_a_time(self):
        """par at two points (result runs, their second data sets, cycle runs under two timings, drawn jobs), and par
        with a dropped weight sign: the same record, and the same refusal with the same record, whether the runs go
        one at a time or two at a time; only the timing differs."""
        t = small_task(points=2, seeds=3, timings=[FULL, SLOW15], draws=2)
        sign = self.edit("$signed(w_act) * $signed({1'b0, x_in})",
                         "$signed({1'b0, w_act[14:0]}) * $signed({1'b0, x_in})")
        got = {}
        for jobs in ("1", "2"):
            with mock.patch.dict(os.environ, {explore.JOBS_ENV: jobs}):
                rec = self.check(f"par_jobs{jobs}", self.par, task=t)
                with self.assertRaises(explore.Reject) as cm:
                    self.check(f"sign_jobs{jobs}", sign, task=t)
            self.assertEqual([p["timing"]["jobs"] for p in rec["points"]], [int(jobs)] * 2)
            got[jobs] = (untimed_record(rec), cm.exception.msg, untimed_record(cm.exception.record))
        self.assertEqual(got["1"], got["2"])
        self.assertIn("the reference is", got["2"][1])


def untimed_record(x):
    """A record of check/explore.py without its wall-clock fields (`timing`, `seconds`, `build_seconds`)."""
    if isinstance(x, dict):
        return {k: untimed_record(v) for k, v in x.items() if k not in ("timing", "seconds", "build_seconds")}
    if isinstance(x, list):
        return [untimed_record(v) for v in x]
    return x


class Runs(unittest.TestCase):
    """check/explore.py `Runs`, without a simulator: items run two at a time, the largest first and then in the order
    they were queued; the check judges them in that order, so the first failure it reports is the one a run one at a
    time reports, and the items it would not have reached are stopped."""

    def run_items(self, width, items):
        seen = []

        def item(name, seconds, fails, note, cancel):
            end = time.time() + seconds
            while time.time() < end:
                if cancel is not None and cancel.is_set():
                    seen.append(("stopped", name))
                    raise explore.Cancelled()
                time.sleep(0.01)
            seen.append(("done", name))
            if fails:
                raise explore.Reject(f"{name} fails")
            return name
        runs = explore.Runs(width)
        ks = [runs.add(work, item, name, secs, fails) for name, work, secs, fails in items]
        try:
            return explore._judged(runs, lambda: [runs.get(k) for k in ks]), seen
        except explore.Reject as e:
            return e.msg, seen

    ITEMS = [("a", 1, 0.3, False), ("b", 1, 0.1, True), ("long", 100, 30, False), ("d", 1, 0.1, True)]

    def test_two_at_a_time_the_first_failure_in_order_and_the_rest_stopped(self):
        t0 = time.time()
        said, seen = self.run_items(2, self.ITEMS)
        self.assertEqual(said, "b fails")
        self.assertLess(time.time() - t0, 10)                       # the long item was stopped, not waited for
        self.assertIn(("stopped", "long"), seen)
        self.assertEqual(seen[:2], [("done", "a"), ("done", "b")])

    def test_one_at_a_time_runs_nothing_ahead(self):
        said, seen = self.run_items(1, self.ITEMS)
        self.assertEqual((said, seen), ("b fails", [("done", "a"), ("done", "b")]))
        self.assertEqual(self.run_items(1, [("a", 1, 0, False), ("b", 9, 0, False)]), (["a", "b"], [("done", "a"),
                                                                                                    ("done", "b")]))

    def test_the_number_at_once(self):
        with mock.patch.dict(os.environ, {explore.JOBS_ENV: ""}):
            self.assertEqual(explore.explore_jobs(), 2)
        with mock.patch.dict(os.environ, {explore.JOBS_ENV: "1"}):
            self.assertEqual(explore.explore_jobs(), 1)
        with mock.patch.dict(os.environ, {explore.JOBS_ENV: "two"}), self.assertRaises(explore.InfraError):
            explore.explore_jobs()


if __name__ == "__main__":
    unittest.main()
