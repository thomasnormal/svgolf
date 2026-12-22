#!/usr/bin/env python3.12
"""check.py on an exploration task (kind `explore-stream`, tasks/gemm), no Lean: the stages of an `--unproved` run and
its result, what is refused before any simulation, and that nothing of it is ever accepted.

    python3.12 tests/checker/test_explore.py

The runs use `--no-score` (the composed score takes minutes: score/test_hier.py and tests/gemm/test_gemm.py test its
parts). The simulation needs Verilator; without it the run tests are SKIPPED.
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
SVGOLF = os.path.dirname(os.path.dirname(HERE))
TASK = os.path.join(SVGOLF, "tasks", "gemm")
PAR = os.path.join(TASK, "reference", "par.sv")
PAR_DECL = os.path.join(TASK, "reference", "par.json")
sys.dont_write_bytecode = True
import importlib.util
sys.path[:0] = [SVGOLF, os.path.join(SVGOLF, "check"), os.path.join(SVGOLF, "score")]
_explore_spec = importlib.util.spec_from_file_location("svgolf_explore_test", os.path.join(SVGOLF, "check", "explore.py"))
explore = importlib.util.module_from_spec(_explore_spec)
_explore_spec.loader.exec_module(explore)
sys.dont_write_bytecode = True
def simulator_status():
    """Return whether the selected simulator tools can start, with a skip-safe reason.

    A stale wrapper can be present on PATH while its environment has been removed.
    Treat that as unavailable here so the exploration test reports an infrastructure
    skip instead of failing before check.py can emit result JSON.
    """
    verilator = os.environ.get("SVGOLF_VERILATOR") or shutil.which("verilator")
    if not verilator:
        return False, "needs Verilator 5, make and a C++ compiler"
    if not shutil.which("make"):
        return False, "needs Verilator 5, make and a C++ compiler"
    try:
        p = subprocess.run([verilator, "--version"], capture_output=True, text=True,
                           check=True, timeout=10)
    except (OSError, subprocess.SubprocessError) as e:
        return False, f"Verilator cannot start: {e}"
    if not p.stdout.startswith("Verilator 5."):
        return False, f"needs Verilator 5, found {p.stdout.strip()!r}"
    return True, ""


HAVE_SIM, SIMULATOR_REASON = simulator_status()
needs_sim = unittest.skipUnless(HAVE_SIM, SIMULATOR_REASON)



def run_check(*args, timeout=1200):
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    p = subprocess.run([sys.executable, os.path.join(SVGOLF, "check.py"), *args], capture_output=True, text=True,
                       timeout=timeout, env=env, cwd=SVGOLF)
    try:
        return p.returncode, json.loads(p.stdout), p.stderr
    except ValueError:
        return p.returncode, None, p.stdout + p.stderr


class Explore(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.mkdtemp(prefix="svgolf-explore-check-")
        with open(PAR) as fh:
            cls.par = fh.read()

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.tmp, ignore_errors=True)

    def design(self, name, old=None, new=None):
        text = self.par
        if old is not None:
            self.assertEqual(text.count(old), 1, old)
            text = text.replace(old, new)
        path = os.path.join(self.tmp, name)
        with open(path, "w") as fh:
            fh.write(text)
        return path

    def test_non_gemm_oracle_can_bound_jobs_without_lge(self):
        """A stream task with its own job fields may supply the cycle bound without inventing GEMM's LGE."""
        class RowOracle:
            @staticmethod
            def max_cycles(job_list, point, cfg, memory):
                return 321

        self.assertEqual(explore.max_cycles([{"rows": 3}], {"SCORE_W": 8}, {}, None, RowOracle), 321)

    @needs_sim
    def test_an_unproved_run_passes_every_stage_and_is_never_accepted(self):
        rc, res, err = run_check(TASK, PAR, "--unproved", "--declare", PAR_DECL, "--no-score")
        self.assertEqual(rc, 0, err)
        self.assertEqual((res["task"], res["stage"], res["accepted"], res["unproved_ok"], res["exploration"]),
                         ("gemm", "unproved", False, True, True))
        self.assertEqual(res["errors"], [])
        for stage in ("source", "declare", "extract", "banlist", "fourstate", "clocked_rules", "explore"):
            self.assertIn(stage, res["stages"])
        for stage in ("trusted", "design", "solution", "comparator", "ppa", "score", "hier"):
            self.assertNotIn(stage, res["stages"])                     # no Lean stage, and --no-score: no score
        self.assertNotIn("score", res)
        self.assertIsNone(res["stages"]["task"]["statement"])
        # no measured or declared period: the scored parameters run at T_BEAT = 1,875 ps (LAT 22), said as a preview
        self.assertEqual(res["stages"]["extract"]["points"],
                         ["LGE=2,LAT=3", "LGE=2,LAT=1", "LGE=3,LAT=2", "LGE=4,LAT=5", "LGE=7,LAT=22"])
        self.assertEqual(res["stages"]["declare"]["layout"], "canonical")
        self.assertTrue(any("cycle counts are a preview" in n for n in res["notes"]))
        self.assertTrue(any("nothing is proved and the design is not accepted" in n for n in res["notes"]))
        self.assertEqual(res["stages"]["explore"]["scored_period"]["source"], "notional")
        pts = res["stages"]["explore"]["points"]
        self.assertEqual(len(pts), 5)
        self.assertEqual(pts[4]["params"], {"LGE": 7, "LAT": 22})          # the scored parameters, short jobs
        self.assertEqual(pts[4]["timings"], [{"period": 1875, "tlat": 40000, "tbeat": 1875}])
        self.assertIn("skipped", pts[4]["scored_job"])                 # the scored job's run comes with the score
        self.assertTrue(all(len(p["draws"]) >= 3 for p in pts))        # drawn jobs at every point
        self.assertTrue(all(p["results"]["independence"] for p in pts))
        self.assertIn("skipped", pts[0]["netlist"])                    # the netlist comes with the score

    def test_the_period_argument_is_for_a_run_without_a_score(self):
        rc, res, err = run_check(TASK, PAR, "--unproved", "--declare", PAR_DECL, "--period-ps", "1652")
        self.assertEqual(rc, 2, err)
        self.assertIn("--period-ps is for a --no-score run", res["errors"][0])
        decl = os.path.join(self.tmp, "fast.json")
        with open(PAR_DECL) as fh:
            d = json.load(fh)
        with open(decl, "w") as fh:
            json.dump(dict(d, period_ps=39), fh)                       # LAT 1026: outside the parameter's range
        rc, res, err = run_check(TASK, PAR, "--unproved", "--declare", decl, "--no-score")
        self.assertEqual((rc, res["stage"]), (1, "declare"), err)
        self.assertIn("outside the parameter's range", res["errors"][0])

    def test_a_proof_cannot_be_checked_against_a_task_without_a_statement(self):
        lean = os.path.join(self.tmp, "Solution.lean")
        with open(lean, "w") as fh:
            fh.write("import Submission.Design\n")
        rc, res, err = run_check(TASK, PAR, lean, "--no-score")
        self.assertEqual(rc, 2, err)
        self.assertEqual(res["stage"], "infrastructure")
        self.assertIn("has no trusted statement yet", res["errors"][0])

    def test_the_score_needs_a_cycle_formula(self):
        decl = os.path.join(self.tmp, "nocycles.json")
        with open(decl, "w") as fh:
            json.dump({"cycles": None, "layout": None}, fh)
        rc, res, err = run_check(TASK, PAR, "--unproved", "--declare", decl)
        self.assertEqual((rc, res["stage"]), (1, "declare"), err)
        self.assertIn("no cycle formula is declared", res["errors"][0])

    def test_a_gemm2_layout_that_is_not_a_bijection_is_refused_at_declare(self):
        """gemm2 (2026-12-03): the declare stage verifies the data and weight layouts at every job size the check will
        run, before the extractor or any simulation, and names the first index two entries share."""
        g2 = os.path.join(SVGOLF, "tasks", "gemm2")
        decl = os.path.join(self.tmp, "g2bad.json")
        with open(os.path.join(g2, "reference", "par.json")) as fh:
            d = json.load(fh)
        with open(decl, "w") as fh:
            json.dump(dict(d, data="i*batch + b - b%2"), fh)
        rc, res, err = run_check(g2, os.path.join(g2, "reference", "par.sv"), "--unproved", "--declare", decl,
                                 "--no-score")
        self.assertEqual((rc, res["stage"]), (1, "declare"), err)
        self.assertIn("the declared layout is not a bijection at LAT=3,LGE=2,LGR=0", res["errors"][0])
        self.assertIn("(i, b) = (0, 1)", res["errors"][0])
        self.assertNotIn("extract", res["stages"])

    def test_a_bad_declaration_is_refused(self):
        decl = os.path.join(self.tmp, "bad.json")
        with open(decl, "w") as fh:
            json.dump({"cycles": "__import__('os').system('true')", "layout": None}, fh)
        rc, res, err = run_check(TASK, PAR, "--unproved", "--declare", decl, "--no-score")
        self.assertEqual((rc, res["stage"]), (1, "declare"), err)
        self.assertIn("the declared cycle formula", res["errors"][0])

    def test_a_declared_abc_script_outside_the_allowed_set_is_refused_before_anything_runs(self):
        """2026-12-02: the declaration's `abc_script` is read by score/abc_script.py's parser at the `declare` stage,
        before the extractor, any simulation or any synthesis; a command outside the allowed set is named."""
        decl = os.path.join(self.tmp, "script.json")
        with open(PAR_DECL) as fh:
            d = json.load(fh)
        d["abc_script"] = "strash; dc2; zeropo -N 0; strash; &get -n; &dch -f"
        with open(decl, "w") as fh:
            json.dump(d, fh)
        rc, res, err = run_check(TASK, PAR, "--unproved", "--declare", decl, "--no-score")
        self.assertEqual((rc, res["stage"]), (1, "declare"), err)
        self.assertIn("the declared ABC script (abc_script): the ABC script's command 3, `zeropo`, is not an allowed "
                      "command", res["errors"][0])
        self.assertNotIn("extract", res["stages"])

    def test_another_port_width_is_refused_at_extract(self):
        sv = self.design("wide.sv", "  output gemm_pkg::seg_t         y_addr,", "  output logic [21:0]            y_addr,")
        rc, res, err = run_check(TASK, sv, "--unproved", "--declare", PAR_DECL, "--no-score")
        self.assertEqual((rc, res["stage"]), (1, "extract"), err)
        self.assertIn("`y_addr` is 22 bits wide, the task's is 21 bits", res["errors"][0])

    def test_a_struct_port_may_be_a_plain_vector_of_its_width(self):
        """The check compares names, directions and widths: a port declared as a vector of the struct's width carries
        the same bits in the same order (the package's field order is the layout). Shown on a design that passes the
        port check and is refused at the next stage, for a banned operator."""
        with open(PAR) as fh:
            text = fh.read()
        for old, new in (("  output gemm_pkg::seg_t         y_addr,", "  output logic [20:0]            y_addr,"),
                         ("            lgq   <= 3'(job.lgn - 4'(LGE));",
                          "            lgq   <= 3'((job.lgn - 4'(LGE)) / job.lgn[1:0]);")):
            self.assertEqual(text.count(old), 1, old)
            text = text.replace(old, new)
        sv = os.path.join(self.tmp, "plain.sv")
        with open(sv, "w") as fh:
            fh.write(text)
        rc, res, err = run_check(TASK, sv, "--unproved", "--declare", PAR_DECL, "--no-score")
        self.assertEqual((rc, res["stage"]), (1, "banlist"), err)
        self.assertEqual(len(res["stages"]["extract"]["points"]), 5)          # the port check passed at every point

    def test_a_port_the_stores_do_not_have_is_refused_at_extract(self):
        """Decided 2026-12-02: the result store has no read path, the activation store no write path, and each store
        one port. A design cannot read results back, write activations or read two segments a cycle: it has no port
        for it, and a design that declares one is refused by the port check, by name."""
        for name, old, new, words in (
                ("readback.sv", "  output logic                   y_wr,",
                 "  input  logic [16*(1<<LGE)-1:0] y_q,\n  output logic                   y_wr,", "y_q"),
                ("xwrite.sv", "  output logic                   x_rd,",
                 "  output logic                   x_wr,\n  output logic                   x_rd,", "x_wr"),
                ("tworeads.sv", "  input  logic [16*(1<<LGE)-1:0] x_data,",
                 "  input  logic [16*(1<<LGE)-1:0] x_data,\n  output gemm_pkg::seg_t         x_addr2,", "x_addr2")):
            with self.subTest(design=name):
                rc, res, err = run_check(TASK, self.design(name, old, new), "--unproved", "--declare", PAR_DECL,
                                         "--no-score")
                self.assertEqual((rc, res["stage"]), (1, "extract"), err)
                self.assertIn("its ports are not the task's", res["errors"][0])
                self.assertIn(f"'{words}'", res["errors"][0])

    def test_an_interface_is_refused_at_the_source_gate(self):
        """Decided 2026-12-02: an exploration task's design declares no SystemVerilog interface or modport (the
        pinned Yosys reads a module with interface ports alone without an error, as implicit one-bit wires);
        refused by name before anything runs."""
        sv = self.design("ifc.sv", "module gemm #(", "interface bus_if;\n  logic v;\n  modport m (input v);\n"
                         "endinterface\nmodule gemm #(")
        rc, res, err = run_check(TASK, sv, "--unproved", "--declare", PAR_DECL, "--no-score")
        self.assertEqual((rc, res["stage"]), (1, "source"), err)
        self.assertIn("`interface`", res["errors"][0])
        self.assertIn("`modport`", res["errors"][0])
        self.assertNotIn("extract", res["stages"])

    def test_the_tasks_package_is_not_the_designs(self):
        with open(os.path.join(TASK, "gemm_pkg.sv")) as fh:
            pkg = fh.read()
        sv = self.design("ownpkg.sv", "module gemm #(", pkg + "module gemm #(")
        rc, res, err = run_check(TASK, sv, "--unproved", "--declare", PAR_DECL, "--no-score")
        self.assertEqual((rc, res["stage"]), (1, "source"), err)
        self.assertIn("declares the package `gemm_pkg`, which the task provides", res["errors"][0])

    def test_another_parameter_is_refused_at_extract(self):
        sv = self.design("param.sv", "module gemm #(parameter int LGE = 2, parameter int LAT = 3) (",
                         "module gemm #(parameter int LGE = 2, parameter int LAT = 3, parameter int FAST = 0) (")
        rc, res, err = run_check(TASK, sv, "--unproved", "--declare", PAR_DECL, "--no-score")
        self.assertEqual((rc, res["stage"]), (1, "extract"), err)
        self.assertIn("must have exactly the parameters ['LGE', 'LAT']", res["errors"][0])

    def test_a_banned_operator_is_refused(self):
        sv = self.design("div.sv", "            lgq   <= 3'(job.lgn - 4'(LGE));",
                         "            lgq   <= 3'((job.lgn - 4'(LGE)) / job.lgn[1:0]);")
        rc, res, err = run_check(TASK, sv, "--unproved", "--declare", PAR_DECL, "--no-score")
        self.assertEqual((rc, res["stage"]), (1, "banlist"), err)

    def test_declare_is_for_exploration_tasks_only(self):
        rc, res, err = run_check(os.path.join(SVGOLF, "tasks", "arbiter"),
                                 os.path.join(SVGOLF, "tasks", "arbiter", "reference", "rr_mask.sv"), "--unproved",
                                 "--declare", PAR_DECL, "--no-score", "--no-trusted-build")
        self.assertEqual(rc, 2, err)
        self.assertIn("are for an exploration task", res["errors"][0])


class EffectivePeriod(unittest.TestCase):
    """check.py's `scored_hier` on a stand-in for the synthesis (no Yosys): the effective period is the larger of the
    declared and the composed one, and LAT follows it to a fixed point."""

    @classmethod
    def setUpClass(cls):
        import importlib.util
        sys.path[:0] = [SVGOLF, os.path.join(SVGOLF, "check"), os.path.join(SVGOLF, "score")]
        spec = importlib.util.spec_from_file_location("svgolf_check_for_explore_test", os.path.join(SVGOLF, "check.py"))
        cls.check = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(cls.check)
        import hier
        cls.hier = hier
        with open(os.path.join(TASK, "task.json")) as fh:
            cls.task = json.load(fh)

    def run_with(self, composed, declared):
        """scored_hier with hier.score_design answering `composed(LAT)` ps; returns (result, the LATs synthesized)."""
        calls, orig = [], self.hier.score_design

        def fake(sources, top, params, work, check_rule=True, progress=None, **kw):     # script=, jobs=, ...
            calls.append(params["LAT"])
            return {"module_period_ps": composed(params["LAT"])}
        self.hier.score_design = fake
        try:
            return self.check.scored_hier(self.task, "d.sv", "gemm", declared, "/nonexistent", lambda *a: None), calls
        finally:
            self.hier.score_design = orig

    def test_the_measured_period_without_a_declaration(self):
        (cols, params, period), calls = self.run_with(lambda lat: 2119, None)
        self.assertEqual((params, period, calls), ({"LGE": 7, "LAT": 19}, 2119, [22, 19]))

    def test_a_declared_period_may_only_slow_the_clock(self):
        (_, params, period), calls = self.run_with(lambda lat: 2119, 2500)
        self.assertEqual((params, period, calls), ({"LGE": 7, "LAT": 16}, 2500, [16]))
        (_, params, period), calls = self.run_with(lambda lat: 2119, 1600)         # faster than the design: ignored
        self.assertEqual((params, period, calls), ({"LGE": 7, "LAT": 19}, 2119, [25, 19]))

    def test_a_period_that_moves_lat_forever_is_refused(self):
        with self.assertRaises(self.check.Reject) as cm:
            self.run_with(lambda lat: 2500 if lat >= 20 else 1500, None)                # LAT 22, 16, 27, 16, ...
        self.assertIn("without a fixed point", cm.exception.msg)


if __name__ == "__main__":
    unittest.main()
