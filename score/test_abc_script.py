#!/usr/bin/env python3.12
"""Tests for score/abc_script.py, an entry's declared ABC script (decided 2026-12-01).

    python3.12 score/test_abc_script.py

The parser and its refusals run always. The flow tests need the rating build of Yosys (or $SVGOLF_YOSYS) and are
SKIPPED without it: the commands Yosys hands ABC are the ones `commands` gives (read back from ABC's script file),
every allowed command and flag (numbers at both ends of their ranges) runs in the pinned build, and today's script
without its two sequential no-ops, declared, maps exactly as the pinned script does.
"""
import importlib.util
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
SVGOLF = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import abc_script  # noqa: E402
import hier  # noqa: E402
import score  # noqa: E402

GATES = "AND,NAND,OR,NOR,XOR,XNOR,ANDNOT,ORNOT,MUX"
# every allowed command and flag at least once, numbers at both ends of their ranges
EVERY = (
    "strash; &get -n",
    "strash; balance; balance -l -d -s -x; &get -n",
    "strash; rewrite; rewrite -l -z; &get -n",
    "strash; refactor -N 2; refactor -N 12 -l -z; refactor; &get -n",
    "strash; resub -K 4 -N 0; resub -K 16 -N 3 -l -z; resub; &get -n",
    "strash; dc2; dc2 -b -l; &get -n",
    "strash; drw; drw -l -z; drf; drf -l -z; &get -n",
    "strash; &get -n; &st; &b; &b -d -a -s; &syn2; &dc2; &dc2 -l",
    "strash; &get -n; &dch; &put; strash; &get -n; &dch -f",
    "strash; &get -n; &fraig -x; &put; dc2; strash; &get -n; &if -g; &if -g -K 3; &if -g -K 8; &st; &sopb; &dsdb",
)
# Yosys 0.53's default script for `abc -g` without its two sequential commands (scorr, dretime: no flip-flop reaches
# ABC in the flow), as a declaration writes it: the checker's tail `&nf; &put` completes it
TODAY_DECLARED = "strash; &get -n; &fraig -x; &put; dc2; strash; &get -n; &dch -f"
DESIGN = """
module t (input logic clk, input logic [7:0] a, b, input logic s, output logic [15:0] p, output logic [8:0] q);
  logic [15:0] m;
  assign m = a * b;
  always_ff @(posedge clk) begin
    p <= s ? m : m ^ {a, b};
    q <= a + b;
  end
endmodule
"""


class Parse(unittest.TestCase):
    def test_a_script_is_read_and_written_back_canonically(self):
        self.assertEqual(abc_script.canonical("strash;dc2 ;  strash; &get -n;&dch -f"),
                         "strash; dc2; strash; &get -n; &dch -f")
        self.assertEqual(abc_script.yosys_argument("strash; resub -K 10 -N 2; &get -n; &if -g -K 6"),
                         "+strash;resub,-K,10,-N,2;&get,-n;&if,-g,-K,6;&nf;&put")
        self.assertEqual(abc_script.commands("strash; &get -n")[-2:], ["&nf", "&put"])
        self.assertEqual(abc_script.sha256("strash;&get -n"), abc_script.sha256("strash; &get -n"))
        self.assertEqual(abc_script.check(None), (None, None))
        for s in EVERY + (TODAY_DECLARED,):
            with self.subTest(script=s):
                self.assertEqual(abc_script.canonical(s), s)

    def test_every_allowed_command_and_flag_is_in_the_flow_tests(self):
        """The flow tests below run EVERY: each command of the list and each of its flags (a number at both ends of
        its range)."""
        words = [abc_script.parse(s) for s in EVERY]
        for cmd, (_, flags, why) in abc_script.ALLOWED.items():
            with self.subTest(command=cmd):
                self.assertTrue(why)
                used = [c for w in words for c in w if c[0] == cmd]
                self.assertTrue(used, cmd)
                for f, rng in flags.items():
                    vals = {c[c.index(f) + 1] if rng else True for c in used if f in c}
                    self.assertTrue(vals, f"{cmd} {f}")
                    if rng:
                        self.assertTrue({str(rng[0]), str(rng[1])} <= vals, f"{cmd} {f} {vals}")

    def refused(self, script, *words):
        with self.assertRaises(abc_script.ScriptError) as cm:
            abc_script.parse(script)
        for w in words:
            self.assertIn(w, str(cm.exception))
        ok, why = abc_script.check(script)
        self.assertIsNone(ok)
        self.assertEqual(why, str(cm.exception))

    def test_what_is_refused_and_the_word_named(self):
        self.refused("strash; dc2; zeropo -N 0; &get -n", "command 3, `zeropo`", "not an allowed command")
        self.refused("strash; source x; &get -n", "`source`")
        self.refused("strash; &get -n x.aig", "'.'")
        self.refused("strash; &get -n foo", "`foo` is not an allowed flag of `&get`")
        self.refused("strash; &get -n; !ls", "'!'")
        self.refused("strash; &get -n; &dch -f 'x'", "\"'\"")
        self.refused("strash; alias x dc2; &get -n", "`alias`")
        self.refused("strash; fraig; &get -n", "`fraig`", "known bugs")
        self.refused("strash; scorr; &get -n", "`scorr`", "sequential")
        self.refused("strash; &get -n; &nf", "`&nf`", "fixed tail")
        self.refused("strash; &get -n; &if -K 6", "`&if` only with `-g`")
        self.refused("strash; &get; &st", "`&get` only with `-n`")
        self.refused("strash; refactor -N 13; &get -n", "`-N 13` is outside 2 to 12")
        self.refused("strash; resub -K; &get -n", "`-K` is followed by one integer")
        self.refused("strash; resub -K 010; &get -n", "`-K` is followed by one integer")
        self.refused("strash; dc2 -l -l; &get -n", "the flag `-l` twice")
        self.refused("strash;; &get -n", "command 2 is empty")
        self.refused("strash; &get -n;", "command 3 is empty")
        self.refused("dc2; &get -n", "starts with `strash`")
        self.refused("strash; dc2", "ends outside the & space")
        self.refused("strash; &get -n; &put", "ends outside the & space")
        self.refused("strash; &st; &get -n", "`&st`, works in the & space")
        self.refused("strash; &get -n; dc2", "`dc2`, works on the classic AIG")
        self.refused("strash; &get -n; &get -n", "already in the & space")
        self.refused("strash; &put; &get -n", "not in the & space")
        self.refused("strash; " + "dc2; " * 39 + "&get -n", "commands, over the cap of 40")
        self.refused("strash; " + "balance -l -d -s -x; " * 50 + "&get -n", "characters, over the cap of 1000")
        self.refused(7, "a string of ABC commands")

    def test_the_search_draws_from_the_allowed_set_only(self):
        """score/abc_search.py: every profile, the prior, every unit before every tail render to a script the parser
        takes; random draws and climbing steps from a fixed seed repeat exactly."""
        import random
        import abc_search
        for name, (units, tail) in {**abc_search.PROFILES, **abc_search.PRIOR}.items():
            with self.subTest(profile=name):
                self.assertIsNotNone(abc_search.render(units, tail))
        for unit in abc_search.UNITS:
            for tail in abc_search.TAILS:
                self.assertIsNotNone(abc_search.render([unit], tail), (unit, tail))
        self.assertEqual(abc_search.render(*abc_search.PROFILES["today"]), TODAY_DECLARED)

        def draws(seed):
            rng, out = random.Random(seed), []
            search = abc_search.Search.__new__(abc_search.Search)
            units, tail = search.random_script(rng)
            for _ in range(20):
                units, tail = search.mutate(rng, units, tail)
                out.append(abc_search.render(units, tail))
            return out
        self.assertEqual(draws(1), draws(1))
        self.assertTrue(all(s is None or abc_script.canonical(s) == s for s in draws(2)))

    def test_the_table_lists_every_command(self):
        table = abc_script.table_markdown()
        for cmd in abc_script.ALLOWED:
            self.assertIn(f"| `{cmd}` |", table)

    def test_the_generated_table_is_the_committed_one(self):
        """score/abc_allowed.md is `abc_script.py --table`'s output (the task's rules link it), and it links the rule
        itself: the section "The ABC script" of tasks/gemm/RULES.md (2026-12-02; before, the task README's Scoring)."""
        with open(os.path.join(HERE, "abc_allowed.md"), encoding="utf-8") as fh:
            self.assertEqual(fh.read(), abc_script.table_file(),
                             "python3.12 score/abc_script.py --table > score/abc_allowed.md")
        self.assertIn("([the task's rule](../tasks/gemm/RULES.md#the-abc-script))", abc_script.table_file())
        with open(os.path.join(HERE, "..", "tasks", "gemm", "RULES.md"), encoding="utf-8") as fh:
            self.assertIn("\n### The ABC script\n", fh.read())


def have_yosys():
    """Yosys and pyslang (score.gate_sources reads the design with it), as score/test_hier.py's flow tests need."""
    if shutil.which(score.yosys_bin()) is None:
        return False
    try:
        import pyslang  # noqa: F401
    except ImportError:
        return False
    return True


def gen_abc_scripts():
    spec = importlib.util.spec_from_file_location("svgolf_gen_abc_scripts_t",
                                                  os.path.join(SVGOLF, "site", "gen_abc_scripts.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


@unittest.skipUnless(have_yosys(), "needs Yosys (the rating build) and pyslang")
class Flow(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.work = tempfile.mkdtemp(prefix="svgolf-abc-test-")
        cls.yosys = score.yosys_bin()
        sv = os.path.join(cls.work, "t.sv")
        with open(sv, "w") as fh:
            fh.write(DESIGN)
        read, _ = score.gate_sources([sv], cls.work)
        cls.il = os.path.join(cls.work, "canon.il")
        score.run_yosys(cls.yosys, score.render_canon(read, "t", {}, cls.il, hier.CANON_HIER), cls.work, "canon",
                        read)
        with open(cls.il) as fh:
            (cls.mod,) = hier.module_texts(fh.read())

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.work, ignore_errors=True)

    def synth(self, tag, script, equiv=False):
        text, _, rec = hier.synth_module(self.yosys, self.mod[0], self.mod[1], os.path.join(self.work, tag), script,
                                         equiv=equiv)
        return (text, rec) if equiv else text

    def test_yosys_hands_abc_the_commands_the_record_shows(self):
        """Read back from ABC's script file (`abc -showtmp -nocleanup`, as site/gen_abc_scripts.py reads the pinned
        one): Yosys's read_blif and read_library, the declared commands with the fixed tail, Yosys's write_blif."""
        gen = gen_abc_scripts()
        script = "strash; resub -K 10 -N 2; dc2 -l; &get -n; &if -g; &st; &dch -f"
        d = os.path.join(self.work, "kept")
        os.makedirs(d)
        ys = os.path.join(d, "kept.ys")
        with open(ys, "w") as fh:
            fh.write(f'read_rtlil "{self.il}"\nsynth -flatten -nofsm -top t\ndfflegalize -cell $_DFF_P_ x\n'
                     f"abc -g {GATES} -script {abc_script.yosys_argument(script)} -showtmp -nocleanup\n")
        log = os.path.join(d, "kept.log")
        proc = subprocess.run(score.yosys_argv(self.yosys) + ["-q", "-l", log, "-s", ys], cwd=d, capture_output=True,
                              text=True, timeout=600)
        self.assertEqual(proc.returncode, 0, proc.stderr[-2000:])
        with open(log) as fh:                     # synth's own `abc -fast` first, then the scored `abc -g ...`
            tmp = re.findall(r"Running ABC command: .* -f (\S+)/abc\.script", fh.read())[-1]
        got = gen.read_script(os.path.join(tmp if os.path.isabs(tmp) else os.path.join(d, tmp), "abc.script"), tmp)
        self.assertEqual(got, [f'read_blif "{gen.TEMP}/input.blif"', f"read_library {gen.TEMP}/stdcells.genlib"]
                         + abc_script.commands(script) + [f"write_blif {gen.TEMP}/output.blif"])

    def test_every_allowed_command_and_flag_runs_in_the_pinned_build(self):
        """... and its netlist is checked equivalent to the module before the script (score/hier.py `equivalence`:
        ABC's &cec, Yosys's own SAT)."""
        nets = {}
        for k, s in enumerate(EVERY):
            with self.subTest(script=s):
                nets[s], rec = self.synth(f"every{k}", s, equiv=True)
                self.assertIn("$_DFF_P_", nets[s])
                self.assertEqual((rec["verdict"], rec["abc"]), ("equivalent", "proved"))
        self.assertGreater(len(set(nets.values())), 3)             # the scripts do differ

    def test_todays_script_declared_maps_as_the_pinned_one(self):
        """Absent means the pinned script; declaring it (without scorr and dretime, which do nothing here) gives the
        same netlist, byte for byte."""
        self.assertEqual(self.synth("pinned", None), self.synth("declared", TODAY_DECLARED))


if __name__ == "__main__":
    unittest.main()
