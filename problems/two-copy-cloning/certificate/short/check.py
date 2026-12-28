#!/usr/bin/env python3
"""Combine the earlier signed coefficients with identities on short words.

This standard-library program computes the final signed comparison twice.
The two expansions of the retained squares and the large shifted-square
calculation have their own verification programs in the same repository.
"""

import argparse
import json
import sys
from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction as Q
from math import ceil
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
P = HERE.parents[1]
OLD = run_path(str(HERE.parent / "retained/check.py"))
SRC = run_path(str(HERE / "sources.py"))
REPLAY = run_path(str(HERE / "second.py"))
TABLE, INC = OLD["TABLE"], OLD["INC"]
require = OLD["require"]
INTERVAL = INC["PREVIOUS"]["INTERVAL"]
E, J, D = OLD["E"], OLD["J"], OLD["D"]
ELL = OLD["ELL"]
SCALE = 81*D**4
RATIO = 4*SCALE // (10**8*OLD["SCALE"])
H = Q(1081529, 10**6)
CUT = Q(57488966429732551, 10**17)
MASSES = (Q(7, 32), Q(1, 4))
INPUT = "8a781b1a1145725953c2ab7d700f7418aded21aa2dae96837f5388d57ed02d8e"
SHORT = "6ce3c574a30b8f1fe90e4854e26e7e33e7353d52e9ec8425ebd840ada231c7a6"
SIGNED = [
    "73c37ce975bf499a4fa043657322d37fb845ea96cf79213821e3fe7848bda077",
    "c69f8d0ad25a63d933d441a2dbcd8241271661667a3edd97d4dc26b48f043472",
]
PRINTED = [
    (459911731437860979959, 459911731437859830983),
    (459911734523884145702, 459911734283303201281),
]
MARGINS = tuple(map(Q, ("-3.7e-16", "-1.2e-17", "-2.7e-7", "-2.7e-7")))


def adjustments():
    data = json.loads(INC["pinned"](HERE / "adjustments.json.gz", INPUT))
    require(set(data) == {"eq", "cut", "h"}, "data fields")
    require(Q(data["h"]) == H > 0 and Q(data["cut"]) == CUT, "parameters")
    rules = data["eq"]
    counts = Counter(rule[0] for rule, _ in rules)
    require(counts == {"trial": 671, "eig": 17, "skew": 89, "diff": 1302}, "counts")
    return rules


def tail(short):
    """Remove the old absolute charges on all words now treated with signs."""
    diagonal, selected, _ = INC["totals"](Counter(short))
    require(tuple(diagonal) == TABLE["DIAGONAL"], "earlier diagonal")
    others = {k: v for k, v in short.items() if k not in (INC["A0"], INC["A1"])}
    require(len(others) == 4978 and INC["digest"](others) == SHORT, "short list")
    remaining = [u-v for u, v in zip(TABLE["PRIMARY"], selected, strict=True)]
    require(min(remaining) >= 0, "negative remainder")
    return remaining


def combine(short, affine, rules):
    """Coefficients of the upper comparison at scale 81 D^4."""
    require(4*SCALE == 10**8 * OLD["SCALE"] * RATIO, "unit conversion")
    require([INC["digest"](a) for a in affine] == OLD["DIGESTS"], "old affine lists")
    require(ELL*E == int(ELL*E), "trial grid")
    constant, slope = (Counter(row) for row in affine)
    extra = Counter()
    INC["vlin"](extra, {"linear": [0]*5, "eq": rules}, int(ELL*E))
    for key, value in extra.items():
        constant[key] += J * value
    for rule, y in rules:
        if rule[0] == "trial":
            slope[OLD["CORE"]["checked_key"](rule[1])] -= J * 16 * 10**10 * y
    base = {k: 81*short.get(k, 0) - RATIO*constant[k] for k in set(short) | set(constant)}
    rate = {k: -RATIO*t for k, t in slope.items()}
    result = [{k: v for k, v in row.items() if v} for row in (base, rate)]
    require(all(len(a)+len(b) <= 4 for row in result for _, _, a, b in row), "word length")
    require([len(row) for row in result] == [6276, 548], "signed support")
    require([INC["digest"](a) for a in result] == SIGNED, "signed comparison")
    return result


def evaluate(pair, z):
    delta = E*(z-ELL)
    return Counter({k: pair[0].get(k, 0)*delta.denominator
                    + pair[1].get(k, 0)*delta.numerator
                    for k in set(pair[0]) | set(pair[1])}), delta.denominator


def row_at(z, short, remaining, affine, rules, net):
    values, den = evaluate(net, z)
    old_row, denom = evaluate(affine, z)
    require(den == denom, "endpoint unit")
    original = {"fixed": old_row, "SCALE": OLD["SCALE"]*den}
    REPLAY["compare"](rules, z, original, short, values, den*SCALE)
    diag, charges, _ = INC["totals"](values)
    fees = [u + 81*den*w for u, w in zip(charges, remaining, strict=True)]
    return {"lambda": str(z), "scale": den*SCALE, "integers": diag+fees}


def corners(rows):
    require(len(rows) == 2 and Q(2299558, 10**6) < 4*CUT < 4*OLD["CUT"] < ELL, "band")
    signs = []
    for i, (row, z) in enumerate(zip(rows, (4*CUT, ELL), strict=True)):
        require(Q(row["lambda"]) == z and row["scale"] > 0, "level")
        d, e, f, g, m, n, r = (Q(x, row["scale"]) for x in row["integers"])
        require(min(f, g, m, n, r) >= 0, "charge signs")
        left = d+f+(H*g+m)/4
        right = e+n+g/(4*H)+r/2
        lo, hi = PRINTED[i]
        require((ceil(10**20*left), ceil(10**20*right)) == (lo, hi), "displayed bounds")
        for a in MASSES:
            b = Q(1, 2)-a
            direct = d*a+e*b+f*a+g*(a*H+b/H)/4+m*a/4+n*b+r*b/2-z
            require(direct == left*a+right*b-z, "distribution")
            rounded = (a*lo+b*hi)/10**20-z
            require(direct <= rounded < MARGINS[len(signs)] < 0, "four signs")
            signs.append(str(direct))
    return signs


def result(short, affine, targets=()):
    rules = adjustments()
    remaining = tail(short)
    net = combine(short, affine, rules)
    rows = [row_at(z, short, remaining, affine, rules, net) for z in (4*CUT, ELL)]
    lower, higher = map(Q, OLD["PREVIOUS"]["strategy_open_interval"])
    cubic = run_path(str(P / "checks/strategies.py"))["cubic"]
    report = INTERVAL["receipt"](lower, higher, CUT, cubic, targets, strict=True)
    report.update(
        model="Unrestricted and commuting two-copy quantum cloning",
        status="Strict upper bound from short signed words",
        previous_upper=str(OLD["CUT"]),
        improvement=str(OLD["CUT"]-CUT),
        word_limit=4, short_labels=6335, pivots=1355, short_nonmass=4978,
        previous_lists_sha256=OLD["DIGESTS"], signed_sha256=SIGNED,
        input_sha256=INPUT, short_sha256=SHORT, tail_charges=remaining,
        center=str(ELL), tangent=str(H), end_masses=list(map(str, MASSES)),
        terms=[len(row) for row in net], tables=rows,
        corner_residuals=corners(rows),
    )
    return report


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--json", action="store_true")
    cli.add_argument("--threshold", type=INTERVAL["threshold"], action="append", default=[])
    args = cli.parse_args()
    require(__debug__, "use assertions")
    with redirect_stdout(sys.stderr):
        short = SRC["recover"]()
        tail(short)
        print("Short signed list checked.", len(short), flush=True)
        affine = OLD["affine"](OLD["load_data"](), OLD["original"](), OLD["table"]())
        report = result(short, affine, args.threshold)
    if args.json:
        print(json.dumps(report, sort_keys=True, indent=2))
        return
    print("Two endpoint expansions agree.")
    print("Signed terms and slopes", *report["terms"])
    print("Four strict residuals", *report["corner_residuals"], sep="\n")
    print("Winning probability strictly below", report["upper_rounded_up"])
    print("Width of the interval between", *report["gap_outward_decimal"])
    for row in report["comparisons"]:
        print(row["threshold"], row["value"])


if __name__ == "__main__":
    main()
