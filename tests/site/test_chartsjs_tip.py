"""charts.js's tooltip placement under node (tests/site/chartsjs_tip_check.js; skipped without node): a tooltip goes
above its mark when it fits there, else below it when it fits there, else as low as its chart's box holds it whole
(2026-11-30: on a phone a tall tooltip of a mark low in the drawing was cut off by the box, on the exploration page
and on a record page's area-time plot alike: the placement is charts.js's one `tipTop` for every chart).

    python3 -m unittest discover -s svgolf/tests/site      (from the lean-surfaces root)
"""
import os
import shutil
import subprocess
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
SITE = os.path.join(os.path.dirname(os.path.dirname(HERE)), "site")


class TipPlacement(unittest.TestCase):
    def test_a_tooltip_stays_whole_in_its_charts_box(self):
        node = shutil.which("node")
        if not node:
            self.skipTest("node is not installed")
        proc = subprocess.run([node, os.path.join(HERE, "chartsjs_tip_check.js"), os.path.join(SITE, "charts.js")],
                              capture_output=True, text=True, timeout=120)
        self.assertEqual(proc.returncode, 0, proc.stdout[-3000:] + proc.stderr[-2000:])
        self.assertRegex(proc.stdout, r"chartsjs_tip_check: \d+ ok, 0 failed")

    def test_every_tooltip_is_placed_by_tiptop(self):
        with open(os.path.join(SITE, "charts.js"), encoding="utf-8") as fh:
            src = fh.read()
        self.assertEqual(src.count("tip.style.top ="), 1)
        self.assertIn("tip.style.top = tipTop(", src)


if __name__ == "__main__":
    unittest.main()
