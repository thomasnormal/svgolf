#!/usr/bin/env python3.12
"""The exploration checker must not present a composed estimate as an ASAP7 score."""
import importlib.util
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
SVGOLF = os.path.dirname(os.path.dirname(HERE))


def load_check():
    spec = importlib.util.spec_from_file_location("svgolf_check_exploration_headline", os.path.join(SVGOLF, "check.py"))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


checkpy = load_check()


class ExplorationHeadline(unittest.TestCase):
    def test_composed_estimate_is_not_printed_as_asap7(self):
        line = checkpy.explore_headline({"score": {"label": "composed", "area_um2": 1, "cycles": 2,
                                               "period_ps": 3, "area_x_time_um2s": 4}})
        self.assertEqual(line, "unproved: ASAP7: not placed and routed yet (composed estimate retained in JSON)")
        self.assertNotIn("cells only", line.lower())
        self.assertNotIn("mm^2", line)

    def test_non_composed_result_has_no_exploration_headline(self):
        self.assertIsNone(checkpy.explore_headline({"score": {"label": "routed"}}))


if __name__ == "__main__":
    unittest.main()
