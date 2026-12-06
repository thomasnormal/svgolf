#!/usr/bin/env python3.12
"""Reproduce the checked reference files without network access."""
from pathlib import Path
import argparse

HERE = Path(__file__).parent
NAMES = {"par": "par.net", "simple_flagged": "simple_flagged.net",
         "dadda_maj5_hybrid": "dadda_maj5_hybrid.net", "balanced_maj5_array": "balanced_maj5_array.net"}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("name", choices=sorted(NAMES))
    parser.add_argument("output", nargs="?", type=Path)
    args = parser.parse_args()
    source = HERE / NAMES[args.name]
    text = source.read_text(encoding="utf-8")
    if args.output:
        args.output.write_text(text, encoding="utf-8")
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
