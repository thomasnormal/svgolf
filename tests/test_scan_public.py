import importlib.util
import os
import tempfile
import unittest


HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
SPEC = importlib.util.spec_from_file_location("scan_public", os.path.join(ROOT, "tools", "scan_public.py"))
scan_public = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(scan_public)


class ScanPublicTest(unittest.TestCase):
    def write(self, root, rel, text):
        path = os.path.join(root, rel)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(text)
        return path

    def test_rejects_host_paths_and_user_names(self):
        with tempfile.TemporaryDirectory() as root:
            path = self.write(root, "design/gemm2/result.json", '"stage": "/scratch' + '/builder/stage"\n')
            findings = scan_public.scan_paths(root, [path], user_name="builder")
            self.assertEqual(len(findings), 2)
            self.assertIn("absolute host path", findings[0])
            self.assertIn("user name", findings[1])

    def test_rejects_lane_only_in_public_design_and_writeup_paths(self):
        with tempfile.TemporaryDirectory() as root:
            design = self.write(root, "design/gemm2/solution.sv", "// lane\n")
            writeup = self.write(root, "leaderboard/writeups/x.html", "this lane\n")
            other = self.write(root, "tests/example.txt", "this lane\n")
            self.assertEqual(len(scan_public.scan_paths(root, [design, writeup, other])), 2)

    def test_clean_file_passes(self):
        with tempfile.TemporaryDirectory() as root:
            path = self.write(root, "design/gemm2/solution.sv", "module gemm2; endmodule\n")
            self.assertEqual(scan_public.scan_paths(root, [path], user_name="builder"), [])

    def test_explicit_fixture_allowlist_skips_only_named_paths(self):
        with tempfile.TemporaryDirectory() as root:
            fixture = self.write(root, "tests/checker/test_advisories.py", 'STAGE = "/tmp' + '/stage"\n')
            public = self.write(root, "design/gemm2/solution.sv", '// ' + '/tmp' + '/stage\n')
            self.assertEqual(scan_public.scan_paths(root, [fixture, public], allow_paths=scan_public.ALLOWED_FIXTURE_PATHS),
                             ["design/gemm2/solution.sv:1: absolute host path"])
