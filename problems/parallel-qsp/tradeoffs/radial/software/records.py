"""Shared checks for the published JSON records and TeX tables."""

import json
from argparse import ArgumentParser
from pathlib import Path

SOURCE = Path(__file__).resolve().parents[1]
TEX = SOURCE.parent if SOURCE.name == "anc" else SOURCE


def verify(name, results, table):
    """Require matching records by default. Regeneration must be explicit."""
    ap = ArgumentParser()
    opts = ap.add_mutually_exclusive_group()
    opts.add_argument(
        "--write", action="store_true", help="regenerate records and table"
    )
    opts.add_argument(
        "--json", action="store_true", help="print the computed records only"
    )
    args = ap.parse_args()
    data = json.dumps(results, indent=2) + "\n"
    if args.json:
        print(data, end="")
        return False
    files = {
        SOURCE / "cases" / (name + ".json"): data,
        TEX / (name + "-table.tex"): table,
    }
    for path, text in files.items():
        if args.write:
            path.write_bytes(text.encode("utf-8"))
        if path.read_bytes() != text.encode("utf-8"):
            raise ArithmeticError(f"record mismatch in {path.name}")
    return True
