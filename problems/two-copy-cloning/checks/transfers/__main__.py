"""Certify a folded two-copy input, optionally searching over its address rows."""

import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from exact import GAMMA, digest, matrix, need, number, read, show, sign
from transfer import Table, price_bound, witness


def examine(data, report, tab=None):
    """Return the validated bounds. Never take a numerical score from the report."""
    tab = tab if tab is not None else Table(data)
    need(isinstance(report, dict) and set(report) == {"input", "rows", "price"},
         "a certificate must contain input, rows, price")
    need(report["input"] == digest(data), "certificate names a different input")
    d = matrix(report["price"], tab.n, tab.n)
    need(isinstance(report["rows"], list) and len(report["rows"]) == 4,
         "expected four row blocks in A, B, C, D order")
    rows = [matrix(r, tab.n, tab.n) for r in report["rows"]]
    upper = price_bound(tab, d)
    lower, corrected = witness(tab, rows)
    need(sign(upper-lower) >= 0, "inconsistent upper and lower values")
    return lower, upper, corrected


def verdict(tab, covered, result=None):
    lines = []
    if result is not None:
        a, b, corrected = result
        lower, upper = number(a/tab.N), number(b/tab.N, True)
        lines.append("Maximum squared endpoint term divided by N, before the correction")
        lines.append(f"  {lower} <= maximum <= {upper}")
        lines.append("Corrected margin divided by N for the supplied rows  " +
                     show(corrected/tab.N))
        if sign(corrected) < 0:
            need(not covered, "conflict with the amplitude bound")
            lines.append("The corrected comparison fails on the completed rows. "
                         "This is a counterexample to the cubic upper bound.")
            return lines
        if sign(tab.budget-GAMMA*b) >= 0:
            covered = True
        if sign(tab.budget-GAMMA*a) < 0:
            need(not covered, "conflict with the uncorrected bound")
            lines.append("These rows defeat the stronger estimate before the correction.")
    if covered:
        lines.append("Certified. This input satisfies the cubic comparison for every orientation.")
    else:
        lines.append("Undecided. The checks give no violation of the corrected comparison.")
    return lines


def run():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="mode", required=True)
    for mode, desc in [("test", "check the commutations and the supplied basis"),
                       ("search", "find and check a certificate with NumPy"),
                       ("verify", "recompute a certificate with exact arithmetic")]:
        cli = sub.add_parser(mode, help=desc)
        cli.add_argument("case", help="JSON matrix input, or - for stdin")
        if mode == "verify":
            cli.add_argument("report", help="JSON certificate, or - for stdin")
        elif mode == "search":
            cli.add_argument("--steps", type=int, default=400,
                             help="iteration budget per smoothing scale")
            cli.add_argument("--json", action="store_true", help="write only the certificate")
    args = p.parse_args()
    if args.mode == "verify":
        need(args.case != "-" or args.report != "-", "only one input may use stdin")
    data = read(args.case)
    tab = Table(data)
    lines, covered = tab.describe()
    if args.mode == "test":
        result = None
    else:
        if args.mode == "verify":
            report = read(args.report)
        else:
            need(args.steps > 0, "steps must be positive")
            from propose import propose
            report = propose(data, tab, args.steps)
        result = examine(data, report, tab)
    lines += verdict(tab, covered, result)
    if args.mode == "search" and args.json:
        print(json.dumps(report, separators=(",", ":")))
    else:
        print("\n".join(lines))


if __name__ == "__main__":
    try:
        run()
    except (OSError, ImportError, ArithmeticError, RuntimeError, ValueError, TypeError) as exc:
        sys.exit("Check failed. " + str(exc))
