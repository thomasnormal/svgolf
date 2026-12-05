#!/usr/bin/env python3
"""Scan public tracked material for host paths and maintainer-only wording."""

import argparse
import getpass
import os
import re
import subprocess
import sys


ABSOLUTE_PATH = re.compile(r"(?<![A-Za-z0-9_])/(?:scratch|home|var/tmp|Users|tmp)(?:/|$)")
LANE_WORD = re.compile(r"\blane\b", re.IGNORECASE)


def tracked_files(root):
    result = subprocess.run(
        ["git", "-C", root, "ls-files", "-z"],
        check=True,
        stdout=subprocess.PIPE,
    )
    return [p.decode() for p in result.stdout.split(b"\0") if p]


def scan_file(path, *, root=None, user_name=""):
    if not os.path.isfile(path):
        return []
    with open(path, "rb") as fh:
        data = fh.read()
    text = data.decode("utf-8", errors="replace")
    problems = []
    for line_number, line in enumerate(text.splitlines(), 1):
        if ABSOLUTE_PATH.search(line):
            problems.append((line_number, "absolute host path"))
        if user_name and user_name.casefold() in line.casefold():
            problems.append((line_number, f"user name {user_name!r}"))
        rel = os.path.relpath(path, root or os.getcwd()).replace(os.sep, "/")
        if (rel.startswith("design/") or rel.startswith("leaderboard/writeups/")) and LANE_WORD.search(line):
            problems.append((line_number, "internal word 'lane'"))
    return problems


def scan_paths(root, paths, *, user_name=""):
    findings = []
    for rel in paths:
        path = rel if os.path.isabs(rel) else os.path.join(root, rel)
        for line_number, reason in scan_file(path, root=root, user_name=user_name):
            shown = os.path.relpath(path, root).replace(os.sep, "/")
            findings.append(f"{shown}:{line_number}: {reason}")
    return findings


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("paths", nargs="*", help="tracked files; defaults to git ls-files")
    parser.add_argument("--root", default=os.getcwd())
    parser.add_argument("--user", default=os.environ.get("SVGOLF_PUBLIC_USER", getpass.getuser()))
    args = parser.parse_args(argv)
    paths = args.paths or tracked_files(args.root)
    findings = scan_paths(args.root, paths, user_name=args.user)
    for finding in findings:
        print(finding)
    return 1 if findings else 0


if __name__ == "__main__":
    sys.exit(main())
