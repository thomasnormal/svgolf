#!/usr/bin/env python3.12
"""WP-S: the tools under the sandbox, on designs the source gate would refuse (so the sandbox is what
stops them here). Needs Yosys, Verilator, make and a C++ compiler, and an active sandbox mechanism; each
half skips with a message when its pieces are missing.

    python3.12 tests/sandbox/test_tools.py

  * Yosys `read_verilog` of `$readmemh("/some/host/file")` loads the file into the netlist (unsandboxed: the
    file's bits are in the RTLIL; measured 2026-10-31). Sandboxed: "Can not open file".
  * Verilator compiles `initial $system("echo pwned > marker")` into the model, and RUNNING the model runs
    the command (unsandboxed: the marker exists). Sandboxed (check/postsynth.py's own `vl_build` and
    `vl_run`): the model runs, its fork is denied, no marker.
"""

import os
import shutil
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
SVGOLF = os.path.dirname(os.path.dirname(HERE))
for p in (os.path.join(SVGOLF, "check"), os.path.join(SVGOLF, "score"), HERE):
    sys.path.insert(0, p)
import sandbox  # noqa: E402
import attacks  # noqa: E402
import postsynth  # noqa: E402
import score  # noqa: E402
import explore  # noqa: E402

HAVE_TOOLS = score.yosys_missing() is None and all(shutil.which(t) for t in ("verilator", "make", "c++"))


def mechanism_works():
    pol = sandbox.configure("auto", log=lambda *a: None)
    ok = pol.active
    sandbox.configure("off")
    return ok


@unittest.skipUnless(HAVE_TOOLS, "the flow's Yosys (score.yosys_missing), verilator, make and c++ are needed")
class ToolAttacks(unittest.TestCase):
    def setUp(self):
        self.tmp = os.path.realpath(tempfile.mkdtemp(prefix="wps-tools-"))

    def tearDown(self):
        sandbox.configure("off")
        shutil.rmtree(self.tmp, ignore_errors=True)

    def yosys_leak(self):
        hexfile = os.path.join(self.tmp, "victim.hex")
        with open(hexfile, "w") as fh:
            fh.write("deadbeef\ncafef00d\n")
        sv = os.path.join(self.tmp, "t.sv")
        with open(sv, "w") as fh:
            fh.write(attacks.YOSYS_READMEMH.replace("@HEXFILE@", hexfile))
        work = os.path.join(self.tmp, "ywork")
        shutil.rmtree(work, ignore_errors=True)
        os.makedirs(work)
        out = os.path.join(work, "out.il")
        try:
            score.run_yosys(score.yosys_bin(), f'read_verilog -sv "{sv}"\nhierarchy -top t\nproc\nmemory_collect\n'
                            f'opt_clean\nwrite_rtlil "{out}"\n', work, "leak", reads=[sv])
        except score.ScoreError as e:
            return None, str(e)
        with open(out) as fh:
            return ("1101111010101101" in fh.read()), ""

    def test_yosys_loads_a_host_file_unsandboxed_and_cannot_sandboxed(self):
        leaked, _ = self.yosys_leak()
        self.assertTrue(leaked, "the attack is not real: Yosys did not load the file")
        if not mechanism_works():
            self.skipTest("no sandbox mechanism on this machine")
        sandbox.configure("require", log=lambda *a: None)
        leaked, err = self.yosys_leak()
        self.assertIsNone(leaked)
        self.assertIn("Can not open file", err)

    def verilator_run(self):
        marker = os.path.join(self.tmp, "marker-" + str(len(os.listdir(self.tmp))))
        sv = os.path.join(self.tmp, "hostile.sv")
        with open(sv, "w") as fh:
            fh.write(attacks.VERILATOR_SYSTEM.replace("@MARKER@", marker))
        work = os.path.join(self.tmp, "vwork")
        shutil.rmtree(work, ignore_errors=True)
        os.makedirs(work)
        exe, _, err = postsynth.vl_build([sv], "t", {}, [("a", 4)], [("y", 4)], work, "hostile", 300, rtl=True)
        self.assertIsNone(err, err)
        rows, _, err = postsynth.vl_run(exe, [("a", 4)], [("y", 4)], [{"a": 3}], work, "hostile", 60)
        return os.path.exists(marker), rows, err

    def test_a_compiled_model_runs_system_unsandboxed_and_cannot_sandboxed(self):
        ran, rows, err = self.verilator_run()
        self.assertTrue(ran, "the attack is not real: the model did not run $system")
        if not mechanism_works():
            self.skipTest("no sandbox mechanism on this machine")
        sandbox.configure("require", log=lambda *a: None)
        ran, rows, err = self.verilator_run()
        self.assertFalse(ran, "the model's $system ran inside the sandbox")
        self.assertEqual(rows, [{"y": "0011"}], err)        # the model itself still computes



class ModelRuntime(unittest.TestCase):
    """The model may read the runtime libraries of a compiler that lives outside the system trees, and only
    those files (a record was refused with "libatomic.so.1: cannot open shared object file" on a machine whose
    compiler came from a package environment)."""

    def setUp(self):
        postsynth._model_runtime.clear()
        self.d = os.path.realpath(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.d, True)
        self.addCleanup(postsynth._model_runtime.clear)

    def fake(self, answers):
        class R:
            def __init__(self, out):
                self.stdout = out
        return lambda cmd, **kw: R(answers.get(cmd[1].split("=", 1)[1], cmd[1].split("=", 1)[1]) + "\n")

    def test_outside_compiler(self):
        lib = os.path.join(self.d, "lib")
        os.makedirs(lib)
        open(os.path.join(lib, "libatomic.so.1.2.0"), "w").close()
        os.symlink("libatomic.so.1.2.0", os.path.join(lib, "libatomic.so.1"))
        run = self.fake({"libatomic.so.1": os.path.join(lib, "libatomic.so.1"),
                         "libstdc++.so.6": "/usr/lib/does-not-exist/libstdc++.so.6"})
        self.assertEqual(postsynth.model_runtime_libs("/x/c++", run), [os.path.join(lib, "libatomic.so.1")])
        exe = os.path.join(self.d, "obj", "VNET")
        os.makedirs(os.path.dirname(exe))
        open(exe, "w").close()
        old = postsynth.cxx_path
        postsynth.cxx_path = lambda: "/x/c++"
        try:
            spec, env = postsynth.model_sandbox(exe, "/v.hex")
        finally:
            postsynth.cxx_path = old
        rt = os.path.join(self.d, "obj", "rt")
        self.assertEqual(env["LD_LIBRARY_PATH"], rt)
        self.assertEqual(os.listdir(rt), ["libatomic.so.1"])      # a copy under the soname, not a link
        self.assertFalse(os.path.islink(os.path.join(rt, "libatomic.so.1")))
        self.assertEqual(spec.read, ["/v.hex", rt])               # nothing outside the work directory
        self.assertEqual(spec.write, [])
        self.assertFalse(spec.fork)

    def test_the_exploration_model_gets_the_same_runtime(self):
        """check/explore.py `model_spec` (2026-11-30): the exploration model reads and writes its run directory and
        reads the same staged runtime; with a system compiler, nothing more."""
        lib = os.path.join(self.d, "lib")
        os.makedirs(lib)
        open(os.path.join(lib, "libatomic.so.1"), "w").close()
        exe = os.path.join(self.d, "obj", "VEXP")
        os.makedirs(os.path.dirname(exe))
        open(exe, "w").close()
        old = postsynth.model_runtime_libs
        postsynth.model_runtime_libs = lambda: [os.path.join(lib, "libatomic.so.1")]
        try:
            spec, env = explore.model_spec(exe, "/run")
        finally:
            postsynth.model_runtime_libs = old
        rt = os.path.join(self.d, "obj", "rt")
        self.assertEqual(env["LD_LIBRARY_PATH"], rt)
        self.assertEqual(os.listdir(rt), ["libatomic.so.1"])
        self.assertEqual((spec.read, spec.write, spec.fork), (["/run", rt], ["/run"], False))
        postsynth.model_runtime_libs = lambda: []
        try:
            spec, env = explore.model_spec(exe, "/run")
        finally:
            postsynth.model_runtime_libs = old
        self.assertNotIn("LD_LIBRARY_PATH", env)
        self.assertEqual((spec.read, spec.write), (["/run"], ["/run"]))

    def test_system_compiler_grants_nothing(self):
        # a compiler that does not know a name echoes it back: not a path, no grant, no loader path
        self.assertEqual(postsynth.model_runtime_libs("/y/c++", self.fake({})), [])
        old = postsynth.cxx_path
        postsynth.cxx_path = lambda: "/y/c++"
        try:
            spec, env = postsynth.model_sandbox("/bin/sh", "/v.hex")
        finally:
            postsynth.cxx_path = old
        self.assertNotIn("LD_LIBRARY_PATH", env)
        self.assertEqual(spec.read, ["/v.hex"])


if __name__ == "__main__":
    unittest.main(verbosity=1)
