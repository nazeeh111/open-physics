#!/usr/bin/env python3
"""Check the two-copy interval and compare any exact decimal or rational thresholds."""

import argparse
from contextlib import redirect_stdout
from fractions import Fraction as Q
from hashlib import sha256
import io
import json
from math import ceil
from pathlib import Path
from runpy import run_path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PROBLEM = HERE.parents[1]
TOOLS = run_path(str(PROBLEM / "checks/interval.py"))
PREVIOUS = Q("0.57488966429732551")
PROOF = "a35a9dec5e237c164dccaf87a110a3c02e164ee02e52f4b2dcceaf6db3ee8db1"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(proof):
    return sha256(json.dumps(proof, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def arithmetic(proof):
    """Recheck the two linear bounds directly from the printed seven-entry rows."""
    h, upper = Q(proof["h"]), Q(proof["cut"])
    lo, hi = map(Q, proof["masses"])
    near, far = proof["tables"]
    center = Q(proof["center"])
    require(Q(near["lambda"]) == 4*upper < 4*PREVIOUS < center == Q(far["lambda"]), "levels")
    require(h > 0 and Q(proof["multiplier"]) > 0 and
            (lo, hi) == (Q("0.21895"), Q("0.23498041")), "mass parameters")
    L, n, t = Q(23, 9), Q(47, 20), Q("1.29955863")
    require(4*upper > 1+t and
            (L-t)*(Q(1, 2)-hi) < ((2*n-1)*(t-Q(1, 4))-n*n*Q(909, 2035))*hi and
            (t-Q(8, 9))*(Q(1, 2)-lo) > Q(369, 700)*lo, "mass bounds")
    for row, target in [(near, 4*upper), (far, center), (proof["slope"], Q(1))]:
        scale = row["scale"]
        require(type(scale) is int and scale > 0 and
                all(type(x) is int for x in row["integers"]), "integer terms")
        d, e, f, g, j, k, r = [Q(x, scale) for x in row["integers"]]
        require(min(f, g, j, k, r) >= 0, "negative absolute charge")
        left, right = d+f+(h*g+j)/4, e+k+g/(4*h)+r/2
        require([ceil(x*10**20) for x in (left, right)] == row["ceilings"], "rounding")
        for a, residual in zip((lo, hi), row["residuals"], strict=True):
            b = Q(1, 2)-a
            direct = a*d+b*e+a*f+(a*h+b/h)*g/4+a*j/4+b*k+b*r/2-target
            require(direct == a*left+b*right-target == Q(residual) < 0, "endpoint sign")
    require(digest(proof) == PROOF, "unrecognized comparison")
    return upper


def replay(mode):
    if mode == "tables":
        return json.loads((PROBLEM / "checks/interval-orbits.json").read_bytes())["certificate"]

    def run(name):
        return json.loads(subprocess.check_output([sys.executable, "-IB", str(HERE / name)]))

    proof = run("check.py")
    if mode == "both":
        require(proof == run("independent.py"), "different coefficient expansions")
    return proof


def compare(proof, targets):
    upper = arithmetic(proof)
    strategy = run_path(str(PROBLEM / "checks/strategies.py"))
    with redirect_stdout(io.StringIO()):
        strategy["original_bounds"]()
        strategy["permutation_checks"]()
        lo, hi = strategy["bracket"]()
    result = TOOLS["receipt"](lo, hi, upper, strategy["cubic"], targets, strict=True)
    result.update(status="Strict bound from permutation averages of short words",
                  model="Unrestricted and commuting two-copy quantum cloning",
                  previous_upper=str(PREVIOUS), improvement=str(PREVIOUS-upper),
                  certificate=proof)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--tables", dest="mode", action="store_const", const="tables",
                        help="use the pinned tables without expanding the columns")
    choice.add_argument("--both", dest="mode", action="store_const", const="both",
                        help="also expand independently and compare every field")
    parser.add_argument("--threshold", action="append", type=TOOLS["threshold"], default=[],
                        help="decimal or fraction from 0 to 1, repeatable", metavar="X")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    try:
        result = compare(replay(args.mode), args.threshold)
    except (AssertionError, ValueError, OSError, TypeError, ArithmeticError,
            KeyError, subprocess.CalledProcessError) as err:
        parser.exit(2, f"Check failed ({type(err).__name__}) {err}\n")
    if args.json:
        print(json.dumps(result, indent=2, sort_keys=True))
        return
    if args.mode == "tables":
        print("Checked the pinned tables. Column expansion skipped.")
    elif args.mode == "both":
        print("Two expansions agree on every coefficient digest, table and sign.")
    else:
        print("Expanded the permutation averages and checked the signed tables.")
    decimal = TOOLS["decimal"]
    a, b = map(Q, result["strategy_open_interval"])
    print("Achieved score strictly between", decimal(a), "and", decimal(b, True))
    print("Unrestricted and commuting values strictly below", result["upper_rounded_up"])
    print("Upper bound minus achieved score lies between", *result["gap_outward_decimal"])
    for row in result["comparisons"]:
        print(row["threshold"], row["value"])


if __name__ == "__main__":
    main()
