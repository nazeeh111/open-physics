#!/usr/bin/env python3
"""Rebuild the selected certificates. Uses the Python standard library and C++20."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
SECTIONS = (
    "sphere",
    "degree9",
    "windows",
    "overlaps",
    "templates",
    "rotations",
    "settings",
    "cells",
    "matrices",
    "axes",
)


def verify_data():
    files = list(ROOT.glob("*.json"))
    records = [
        s.split() for s in (ROOT / "SHA256SUMS").read_text().splitlines() if s.strip()
    ]
    if len(files) != len(records) or {p.name for p in files} != {r[1] for r in records}:
        raise ValueError("Check the file list in SHA256SUMS.")
    for digest, name in records:
        if sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Changed data file {name}")
    print("Data file digests agree.", flush=True)


def execute(name, *args):
    print("Running", name, flush=True)
    run([sys.executable, "-EuB", str(ROOT / name), *args], cwd=ROOT, check=True)


def main():
    arg = ArgumentParser(description=__doc__)
    arg.add_argument(
        "--only", choices=SECTIONS, action="append", help="select a result (repeatable)"
    )
    arg.add_argument(
        "--primary", action="store_true", help="skip second implementations"
    )
    args = arg.parse_args()
    verify_data()
    work = list(args.only or SECTIONS)
    if "overlaps" in work:
        work.insert(work.index("overlaps"), "windows")
    if "cells" in work:
        work.insert(work.index("cells"), "axes")
    for key in dict.fromkeys(work):
        if key == "sphere":
            with TemporaryDirectory(
                prefix="werner-table-", ignore_cleanup_errors=True
            ) as t:
                table = Path(t) / "computed.json"
                execute("check.py", "--table", str(table))
                if not args.primary:
                    execute("orders.py", "--compare", str(table))
        else:
            execute(key + ".py")
            secondary = {
                "degree9": "cartesian.py",
                "overlaps": "cones.py",
                "axes": "potential.py",
                "settings": "zonotope.py",
                "cells": "rings.py",
                "matrices": "prices.py",
                "templates": "meridian.py",
                "rotations": "orthogonal.py",
                "windows": "rodrigues.py",
            }
            if key == "axes":
                execute("witness.py", "--test")
            if not args.primary and key in secondary:
                execute(secondary[key])
    print("Selected comparisons passed.", flush=True)
    if "axes" in work:
        print(
            "The angular comparison uses the small-moment and cap estimates from the cited dyadic rotation proof."
        )
    print("These checks leave unrestricted locality at 173/250 open.")


if __name__ == "__main__":
    main()
