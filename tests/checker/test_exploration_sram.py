#!/usr/bin/env python3.12
"""Regression for exploration extraction of references using task SRAM blocks."""
import importlib.util
import json
import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
SVGOLF = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(SVGOLF, "check"))
import explore  # noqa: E402


def load_check():
    spec = importlib.util.spec_from_file_location("svgolf_check_exploration_sram", os.path.join(SVGOLF, "check.py"))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


checkpy = load_check()


class ExplorationSramExtraction(unittest.TestCase):
    def test_reference_sram_instances_are_available_to_extractor(self):
        task = os.path.join(SVGOLF, "tasks", "gemm2")
        package = os.path.join(task, "gemm2_pkg.sv")
        design = os.path.join(task, "reference", "par.sv")
        with tempfile.TemporaryDirectory(prefix="svgolf-extract-sram-") as d:
            pcanon, _ = checkpy.envelope.gate(package, name="gemm2_pkg.sv")
            dcanon, _ = checkpy.envelope.gate(design, name="par.sv")
            design_source = os.path.join(d, "design_with_package.sv")
            with open(design_source, "w", newline="") as fh:
                fh.write(pcanon + " " + dcanon)
            sram_source = os.path.join(d, "sram_blackbox.sv")
            with open(sram_source, "w") as fh:
                fh.write(explore.sram_models("blackbox"))
            combined = checkpy.exploration_extractor_source(d, design_source, sram_source)
            env_path = os.path.join(d, "design.json")
            proc, cmd = checkpy.envelope.run_extractor(combined, "gemm2", [{"LGE": 2, "LGR": 0, "LAT": 3}], env_path)
            self.assertEqual(proc.returncode, 0, proc.stderr + "\ncommand: " + " ".join(cmd))
            self.assertTrue(os.path.isfile(env_path))
            with open(env_path) as fh:
                envelope = json.load(fh)
            self.assertTrue(any(m.get("name") == "gemm2" for m in envelope["design"]["modules"]))


if __name__ == "__main__":
    unittest.main()
