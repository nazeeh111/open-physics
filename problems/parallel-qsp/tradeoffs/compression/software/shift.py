"""Exact central calibrations and finite tests of the shifted sign argument.

Run without options for the checks. The option --central p R produces p
pairs of zeros at height R and one zero at the origin.
"""

import argparse
import json
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import prod
from pathlib import Path

from effective_check import exp_bracket, green_square
from witness import log_bounds, require, series, unambiguous


def parameters(p, r, bits):
    require(all(type(i) is int for i in (p, r, bits)), "integer inputs required")
    require(
        r >= 13 and p >= 4 * (2 * r**2 + 1) ** 2 and p % 2 == 0,
        "need R>=13 and even p>=4(2R^2+1)^2",
    )
    require(bits >= 1, "need at least one precision bit")
    return F(p, (2 * r**2 + 1) ** 2)


def direction(eta, p, r, target, bits):
    u = 2 * r**2 + (1 + eta) / 2
    y = eta / (2 * u * u - eta)
    terms = max(8, (bits + 4) // 3)
    while True:
        lo, hi = series(y, terms)
        left, right = log_bounds(target, terms)
        if 2 * p * hi < left:
            return -1
        if 2 * p * lo > right:
            return 1
        # A rational ratio strictly between 1 and 2 has p-th power
        # with denominator >=2^p. The denominator of target is <p.
        terms *= 2


def record(p, r, bits, index):
    value = parameters(p, r, bits)
    fourth = value * F(r**2, 1 + r**2) ** 2
    return {
        "equal_degree": {
            "new_zero": [0, r],
            "factor_index_starting_at_one": 2,
            "degree_per_factor": p + 1,
            "cost_fourth_power": [fourth.numerator, fourth.denominator],
        },
        "degree": 2 * p + 1,
        "height": r,
        "pairs": p,
        "bits": bits,
        "eta_numerators": [index, index + 1],
        "counts_in_order_origin_left_right": [[1, p // 2, p // 2], [0, p // 2, p // 2]],
        "cost": {"base": [value.numerator, value.denominator], "power": [1, 4]},
    }


def solve(p, r, bits):
    target = parameters(p, r, bits)
    lo, hi = 0, 2 ** (bits - 1)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if direction(F(mid, 2**bits), p, r, target, bits) < 0:
            lo = mid
        else:
            hi = mid
    return record(p, r, bits, lo)


def validate(data, p, r, bits):
    value = parameters(p, r, bits)
    lo, hi = data["eta_numerators"]
    require(
        type(lo) is int
        and type(hi) is int
        and 0 <= lo < hi <= 2 ** (bits - 1)
        and hi == lo + 1,
        "bad dyadic interval",
    )
    require(
        json.dumps(data, sort_keys=True)
        == json.dumps(record(p, r, bits, lo), sort_keys=True),
        "unexpected model, allocation or cost",
    )
    require(
        direction(F(lo, 2**bits), p, r, value, bits) == -1
        and direction(F(hi, 2**bits), p, r, value, bits) == 1,
        "root outside the proposed interval",
    )
    # Q(y)-Q(1)=(y-1)(y-eta)<=0 for 1/2<=y<=1. Otherwise
    # Q(y)<=U^2-y/2 and p/(2U^2)>=B/2.
    u = 2 * r**2 + (1 + F(hi, 2**bits)) / 2
    require(u <= 2 * r**2 + 1 and p >= value * u * u, "central peak")
    require(p * r * r >= 4 * u * u, "central maximum for equal degrees")
    require(value * r**4 > (1 + r * r) ** 2, "central gain for equal degrees")
    require(10 * 10150 < (2 * r**2) ** 2, "analytic remainder")


def radial():
    count = 0
    rows = [(F(45, 10), F(23, 10)), (F(45, 10), F(3), F(15, 10))]
    grid = [F(j, 2) for j in range(2, 11)]
    for n in range(1, 7):
        rows.extend(tuple(reversed(t)) for t in combinations_with_replacement(grid, n))
    for values in rows:
        parity = len(values) % 2
        for s in {*values, F(0), F(1), F(5), F(6)}:
            y = sum((-1) ** j * min(a, s) for j, a in enumerate(values))
            require(
                parity * min(s, 1) <= y <= min(s, 5) - (1 - parity) * min(s, 1),
                "clipping bound",
            )
            count += 1
    print(len(rows), "radial lists and", count, "affine breakpoint inequalities")


def shift():
    centers = [(F(j, 8), F(0)) for j in (-7, -3, 0, 4, 7)]
    roots = [(F(j, 32), F(1, 64)) for j in (-29, -11, 1, 15, 27)]
    d = F(1, 32)
    n = len(roots)
    entries = {
        (i, j): green_square(roots[i], roots[j]) for i, j in combinations(range(n), 2)
    }
    for z in roots:
        require(
            all((z[0] - u[0]) ** 2 + z[1] ** 2 > F(1, 200) ** 2 for u in centers),
            "circle separation",
        )
    vectors = list(product((-1, 1), repeat=n))
    optima = []
    count = 0
    for parity in product((0, 1), repeat=len(centers)):
        shifted = [
            prod(green_square(z, t) for t, k in zip(centers, parity) if k)
            for z in roots
        ]
        scores = {}
        for s in vectors:
            off = prod(value ** (s[i] * s[j]) for (i, j), value in entries.items())
            scores[s] = off * prod((d * d * c) ** sign for c, sign in zip(shifted, s))
        best = min(scores.values())
        optima.append({s for s, v in scores.items() if v == best})
        for s in optima[-1]:
            for i, z in enumerate(roots):
                others = prod(
                    green_square(z, u) ** s[j] for j, u in enumerate(roots) if i != j
                )
                require((others * d * d * shifted[i]) ** s[i] <= 1, "shifted flip")
                count += 1
    changed = sum(not (opt & optima[0]) for opt in optima)
    require(changed > 0, "correction never changed an optimum")
    require(exp_bracket(F(19, 100))[0] > F(13, 11), "final margin")
    print(
        len(optima) * len(vectors),
        "shifted sign vectors,",
        count,
        "single-flip bounds,",
        changed,
        "parity patterns changing every unshifted optimum",
    )


def checks():
    radial()
    shift()
    for r in (13, 100, 2**40):
        for b in (4, 16, 256):
            p = b * (2 * r**2 + 1) ** 2
            validate(solve(p, r, 35), p, r, 35)
    example = Path(__file__).resolve().parents[1] / "cases/center13.json"
    data = json.loads(
        example.read_text(encoding="utf-8"), object_pairs_hook=unambiguous
    )
    p = 16 * 339**2
    validate(data, p, 13, 35)
    for key, value in (
        ("eta_numerators", [0, 1]),
        ("pairs", 2 * p),
        ("height", 26),
        ("equal_degree", {"degree_per_factor": p}),
        ("cost", {"base": [16, 1], "power": [1, 2]}),
    ):
        try:
            validate({**data, key: value}, p, 13, 35)
        except ValueError:
            continue
        raise ArithmeticError("incorrect certificate accepted")
    print("9 central calibrations, stored example and 5 rejections passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--central", type=int, nargs=2, metavar=("p", "R"))
    parser.add_argument("--bits", type=int, default=35)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    try:
        if args.central is None:
            require(not args.check, "provide --central p R for verification")
            checks()
            return
        p, r = args.central
        if args.check:
            data = json.loads(
                args.check.read_text(encoding="utf-8"), object_pairs_hook=unambiguous
            )
            validate(data, p, r, args.bits)
            print("Verified the central bracket, allocation and exact cost.")
        else:
            data = solve(p, r, args.bits)
            validate(data, p, r, args.bits)
            print(json.dumps(data, indent=2, sort_keys=True))
    except (ValueError, KeyError, TypeError, OSError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
