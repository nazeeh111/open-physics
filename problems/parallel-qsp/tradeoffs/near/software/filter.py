"""Recompute the degree-23 spectral filter and the degree-72 universal table.

Every value that bears on a claim uses rational or integer arithmetic.
The files in cases/ are checked without writing. --print emits fresh JSON.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from json import dumps
from math import ceil, floor
from pathlib import Path

from norms import certify
from universal import require, solve, verify

ROOT = Path(__file__).resolve().parent.parent


def log_bounds(z, steps=40):
    """Rational bounds on log((1+z)/(1-z)), z=1/3 or 1/9."""
    require(Q(0) < z < Q(1), "series argument")
    y = sum(2 * z ** (2 * j + 1) / (2 * j + 1) for j in range(steps))
    return y, y + 2 * z ** (2 * steps + 1) / ((2 * steps + 1) * (1 - z * z))


def budget(ratio):
    # log 40 = 5 log 2 + log(5/4). Check the exact ceiling.
    u, v = log_bounds(Q(1, 3)), log_bounds(Q(1, 9))
    ends = [ceil(20000 * ratio**4 * (5 * x + y)) for x, y in zip(u, v, strict=True)]
    require(ends[0] == ends[1], "unresolved ceiling")
    return ends[0]


def price(d, m):
    # ||(x-1)^m(x+1)^(d-m)|| / 2^d, including zero degree.
    return Q(m**m * (d - m) ** (d - m), d**d)


def endpoint(n, m, k, q):
    report = solve(n, m, k, q)
    verify(n, m, k, q, report)
    ratio = Q(1, 1) / price(n, m)
    delta = 0
    for h, d, i in report["rows"]:
        ratio *= price(d, i) ** h
        delta += h * max(0, n * i - m * d)
    return report, ratio, Q(delta, n)


def numerator(value, scale=100000):
    x = value * scale
    require(2 * (x - floor(x)) != 1, "tie")
    return round(x)


def confirm_ratio(report, K):
    """Use a separate rational log bound on 1<=K<2."""
    require(1 <= K < 2, "filter ratio outside test range")
    lo, hi = log_bounds((K - 1) / (K + 1)) if K > 1 else (Q(0), Q(0))
    den = 1 << report["denominator_power"]
    a, b = report["log_K"]
    require(Q(a, den) <= lo <= hi <= Q(b, den), "log enclosure disagrees")


def make():
    examples = {}
    last = None
    for q in range(12, 24):
        p, K, E = endpoint(23, 1, 2, q)
        require(E == Q(23 - q, 23) and K == price(q, 1) / price(23, 1), "filter formula")
        report = certify(23, 1, 2, q, p, [(1, 0), (-1, 0)], bits=48)
        confirm_ratio(report, K)
        rounds = budget(K)
        require(last is None or rounds < last, "range proxy")
        last = rounds
        examples[q] = dict(
            certificate=p,
            K=str(K),
            K_times_100000=numerator(K),
            trials=rounds,
            copies=2 * rounds,
        )
    width = {}
    for k, E0 in zip(
        range(8, 14), (2, Q(7, 9), Q(2, 3), Q(5, 9), Q(4, 9), Q(4, 9)), strict=True
    ):
        p, K, E = endpoint(72, 28, k, 9)
        require(E == E0, "width figure")
        report = certify(72, 28, k, 9, p, [(1, 0), (-1, 0)])
        confirm_ratio(report, K)
        width[k] = dict(certificate=p, E=str(E), K=str(K))
    return dict(degree_23=examples, degree_72=width)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--print", action="store_true", help="emit fresh JSON instead of comparing")
    args = ap.parse_args()
    data = make()
    packed = dumps(data, indent=2, sort_keys=True) + "\n"
    if args.print:
        print(packed, end="")
        return
    require(
        packed == (ROOT / "cases" / "examples.json").read_text(encoding="utf8"),
        "example differs from the stored certificate",
    )
    for q, v in data["degree_23"].items():
        print(q, v["K_times_100000"], v["trials"], v["copies"])
    print("Certified 12 filter budgets and 6 widths by exact arithmetic.")


if __name__ == "__main__":
    main()
