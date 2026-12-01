"""The ABC script the site shows (decided 2026-12-01: "we should include the abc script somewhere"):
site/content/abc_scripts.json against the flow files and against what the pinned flow hands ABC, and the site's block.

    python3.12 svgolf/tests/site/test_abc_scripts.py

Without tools: the file names the tree's flow files (their sha256 and `abc` lines) and the rating build's pins, each
flow's runs are its `synth` and its `abc` lines with ABC's default scripts, and the site build shows exactly the file's
commands. With the flow's Yosys (the rating build, score/yosys_wasm.py, unless $SVGOLF_YOSYS names another): a fresh
capture (site/gen_abc_scripts.py `capture`, which also requires the run that keeps ABC's files to give the pinned flow's
netlist byte for byte) equals the file; under another build only the scripts and the gate library are compared, since
its netlists may differ from the board's.
"""

import hashlib
import importlib.util
import json
import os
import re
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
SVGOLF = os.path.dirname(os.path.dirname(HERE))
SITE = os.path.join(SVGOLF, "site")
FILE = os.path.join(SITE, "content", "abc_scripts.json")
sys.path.insert(0, SITE)
sys.path.insert(0, os.path.join(SVGOLF, "score"))
sys.dont_write_bytecode = True


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


gen = load("svgolf_gen_abc_scripts", os.path.join(SITE, "gen_abc_scripts.py"))


def recorded():
    with open(FILE, encoding="utf-8") as fh:
        return json.load(fh)


class FileTest(unittest.TestCase):
    def test_the_file_names_the_trees_flow_files(self):
        """A flow file changed without a new capture fails here (and the site build refuses it)."""
        data = recorded()
        self.assertEqual(sorted(data["flows"]), sorted(name for name, *_ in gen.FLOWS))
        for name, flow_file, _, design, _ in gen.FLOWS:
            f = data["flows"][name]
            with self.subTest(flow=name):
                self.assertEqual(f["file"], flow_file)
                with open(os.path.join(SVGOLF, flow_file), "rb") as fh:
                    self.assertEqual(f["sha256"], hashlib.sha256(fh.read()).hexdigest(),
                                     "the flow file changed: python3.12 site/gen_abc_scripts.py --write")
                self.assertEqual(f["abc_lines"], gen.abc_lines(flow_file))
                self.assertEqual(f["design"], design)
                with open(os.path.join(SVGOLF, flow_file), encoding="utf-8") as fh:
                    synth = gen.synth_line(fh.read()).split(" -top")[0]
                self.assertEqual([r["by"].split(" (")[0].split(" -top")[0] for r in f["runs"]],
                                 [synth] + f["abc_lines"])

    def test_the_build_and_the_scripts_are_yosys_defaults(self):
        """Recorded under the rating build's pins; each run is ABC's script file as Yosys writes it: the input read,
        the gate library, the default commands (`abc -fast`: strash; dretime; map; `abc -g`: the long default), the
        output written."""
        import yosys_wasm
        data = recorded()
        self.assertEqual(data["build"], {"version_line": yosys_wasm.PIN["version_line"], "rating_build": True,
                                         "module_sha256": yosys_wasm.PIN["wasm_sha256"]})
        fast = ["strash", "dretime", "map"]
        full = ["strash", "&get -n", "&fraig -x", "&put", "scorr", "dc2", "dretime", "strash", "&get -n", "&dch -f",
                "&nf", "&put"]
        io = ['read_blif "<abc-temp-dir>/input.blif"', "read_library <abc-temp-dir>/stdcells.genlib"]
        for name, f in data["flows"].items():
            with self.subTest(flow=name):
                self.assertEqual([r["script"] for r in f["runs"]],
                                 [io + fast + ["write_blif <abc-temp-dir>/output.blif"],
                                  io + full + ["write_blif <abc-temp-dir>/output.blif"]])
                for r in f["runs"]:
                    gates = [ln.split()[1] for ln in r["genlib"]]
                    self.assertEqual(gates, ["ZERO", "ONE", "BUF", "NOT", "AND", "NAND", "OR", "NOR", "XOR", "XNOR",
                                             "ANDNOT", "ORNOT", "MUX"])


class SiteTest(unittest.TestCase):
    """The site's block shows the file's commands as they are, in one code block per page part (build.py
    `abc_script_text`, `abc_rules_html`); the build refuses a stale file."""

    @classmethod
    def setUpClass(cls):
        cls.build = load("svgolf_build_abc", os.path.join(SITE, "build.py"))

    def test_the_block_is_the_files_commands(self):
        data = recorded()
        for name, f in data["flows"].items():
            with self.subTest(flow=name):
                text = self.build.abc_script_text(f, "mul_n")
                self.assertEqual([ln for ln in text.splitlines() if not ln.startswith("#")],
                                 [c for r in f["runs"] for c in r["script"]])
                self.assertIn(f"# ABC run 2 of 2, {f['file']}: {f['abc_lines'][0]}", text)
                self.assertNotIn("@TOP@", text)

    def test_a_stale_file_is_refused(self):
        data = recorded()
        data["flows"]["combinational"]["sha256"] = "0" * 64

        class FakeSite:
            def content(self, rel):
                return json.loads(json.dumps(data))
        with self.assertRaisesRegex(self.build.BuildError, "gen_abc_scripts.py --write"):
            self.build.abc_scripts(FakeSite())
        data["flows"]["combinational"]["sha256"] = recorded()["flows"]["combinational"]["sha256"]
        self.assertEqual(self.build.abc_scripts(FakeSite())["flows"].keys(), data["flows"].keys())


class CaptureTest(unittest.TestCase):
    """A fresh capture with the flow's Yosys equals the file."""

    def test_a_fresh_capture_is_the_file(self):
        import score
        why = score.yosys_missing()
        if why:
            self.skipTest(why)
        try:
            import pyslang  # noqa: F401  (the source gate)
        except ImportError:
            self.skipTest("needs pyslang (the source gate)")
        got, want = gen.capture(), recorded()
        if got["build"]["rating_build"]:
            self.assertEqual(got, want)
        else:                     # another build ($SVGOLF_YOSYS): its scripts, not its netlists
            for name in want["flows"]:
                self.assertEqual([(r["script"], r["genlib"]) for r in got["flows"][name]["runs"]],
                                 [(r["script"], r["genlib"]) for r in want["flows"][name]["runs"]])


if __name__ == "__main__":
    unittest.main()
