import contextlib
import io
import os
import subprocess
import unittest
from pathlib import Path
from unittest.mock import patch

import tasks.majmul.checker as checker_module
from tasks.majmul.checker import check, validate_netlist
from tasks.majmul.netlist import Netlist
from tasks.majmul.model import make_variant

ROOT = Path(__file__).parent / "attacks"
PAR = Path(__file__).parents[1] / "reference" / "par.net"


class SoundnessAttacks(unittest.TestCase):
    def test_tree_ranges_cover_the_input_space_once(self):
        ranges = checker_module._tree_ranges(8)
        self.assertEqual(len(ranges), 8)
        self.assertEqual(sum((a1 - a0 + 1) * (b1 - b0 + 1) for a0, a1, b0, b1 in ranges), 65536)
        points = {(a, b) for a0, a1, b0, b1 in ranges for a in range(a0, a1 + 1) for b in range(b0, b1 + 1)}
        self.assertEqual(len(points), 65536)

    def test_tree_worker_override_and_exact_reduction(self):
        with patch.dict(os.environ, {"MAJMUL_TREE_WORKERS": "1"}):
            self.assertEqual(checker_module._tree_workers(), 1)
        parts = [
            {"silent_ub": 0.2, "flag_ub": 0.1, "a": 1, "b": 2, "flag_a": 3, "flag_b": 4,
             "resid": 0.01, "inputs": 10, "nodes": 100},
            {"silent_ub": 0.3, "flag_ub": 0.05, "a": 5, "b": 6, "flag_a": 7, "flag_b": 8,
             "resid": 0.02, "inputs": 20, "nodes": 200},
        ]
        result = checker_module._combine_tree_parts(parts, 3e-10, [(0, 0, 0, 0), (1, 1, 1, 1)])
        self.assertEqual((result["silent_ub"], result["a"], result["b"]), (0.3, 5, 6))
        self.assertEqual((result["flag_ub"], result["flag_a"], result["flag_b"]), (0.1, 3, 4))
        self.assertEqual((result["inputs"], result["nodes"], result["parts"]), (30, 300, 2))

    def test_timeout_is_a_clear_no_verdict(self):
        output = io.StringIO()
        timeout = subprocess.TimeoutExpired(["tree_kernel"], 7200)
        with patch.object(checker_module, "check", side_effect=timeout), contextlib.redirect_stdout(output):
            code = checker_module.main([str(PAR)])
        self.assertEqual(code, 2)
        self.assertIn('"error": "time limit"', output.getvalue())
        self.assertTrue(output.getvalue().rstrip().endswith("NO VERDICT: time limit"))
        self.assertNotIn("Traceback", output.getvalue())

    def test_wrong_output_is_caught_exhaustively(self):
        result = check(str(ROOT / "sampled_wrong.net"), max_inputs=256)
        self.assertFalse(result["verdict"]["functional"])

    def test_single_fault_escape_is_not_ignored(self):
        result = check(str(ROOT / "weak_output.net"), tight=True, max_inputs=64)
        self.assertGreater(result["bounds"]["single"]["escaped"], 0)
        self.assertFalse(result["verdict"]["silent"])

    def test_constant_raised_flag_is_refused(self):
        result = check(str(ROOT / "raised_constant.net"), max_inputs=64)
        self.assertFalse(result["verdict"]["functional"])

    def test_constant_clear_flag_does_not_hide_errors(self):
        result = check(str(ROOT / "weak_clear.net"), max_inputs=64)
        self.assertGreater(result["bounds"]["tree"]["silent_ub"], 0)

    def test_structural_attacks_are_refused(self):
        for name in ("unlisted.net", "not_gate.net", "loop.net", "even_bundle.net", "bad_flag.net",
                     "single_flag.net", "bad_repeat.net", "undriven.net"):
            with self.subTest(name=name):
                with self.assertRaises(ValueError):
                    validate_netlist(str(ROOT / name))

    def test_constant_padding_is_evaluated_at_actual_margin(self):
        nl = Netlist.parse((ROOT / "constant_padding.net").read_text())
        variant = make_variant("R0")
        self.assertEqual(nl.gates()[0].ins, [("1", 2), ("0", 1)])
        self.assertLess(variant.p("MAJ3", 3), variant.p("MAJ3", 1))

    def test_sampled_designs_still_get_all_requested_inputs(self):
        result = check(str(ROOT / "sampled_wrong.net"), max_inputs=256)
        self.assertEqual(result["functional"]["total"], 256)

    def test_monte_carlo_lucky_design_is_still_over_bound(self):
        result = check(str(ROOT / "monte_lucky.net"), tight=True, max_inputs=64)
        self.assertTrue(result["verdict"]["functional"])
        self.assertFalse(result["verdict"]["silent"])


if __name__ == "__main__":
    unittest.main()
