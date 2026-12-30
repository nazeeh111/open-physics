"""Independent exact reader for common-weight-v1 JSON.

Uses monomial substitution and a basis change. Does not import the solver.
Use --roots and --gamma to bind a certificate to a specified instance.
"""

import json
import re
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, lcm, prod
from pathlib import Path


def need(ok, why):
    if not ok:
        raise ValueError(why)


def q(s):
    need(type(s) is str and str(F(s)) == s, "expected a reduced rational string")
    return F(s)


def decimal(s, ratio=False):
    """Displayed bounds use exactly seven decimal places or the exact ratio '1'."""
    need(type(s) is str, "displayed numbers must be strings")
    if ratio and s == "1":
        return F(1)
    need(re.fullmatch(r"(?:0|[1-9][0-9]*)\.[0-9]{7}", s) is not None, "decimal format")
    return F(s)


def external(s):
    need(type(s) in (str, int, F), "external input must be exact")
    return F(s)


def integer(n):
    need(type(n) is int, "expected an integer")
    return n


def unique(pairs):
    obj = {}
    for k, v in pairs:
        need(k not in obj, "duplicate key")
        obj[k] = v
    return obj


def multiply(p, b, c):
    """Multiply a polynomial by b+c*t in the power basis."""
    a = [0] * (len(p) + 1)
    for i, x in enumerate(p):
        a[i] += b * x
        a[i + 1] += c * x
    return a


def inventories(roots):
    counts = Counter(roots)
    sites = sorted(counts)
    for ticks in product(*(range(counts[z] + 1) for z in sites)):
        if sum(ticks) != len(roots) // 2:
            continue
        a = tuple(z for z, t in zip(sites, ticks, strict=True) for _ in range(t))
        b = tuple(z for z, t in zip(sites, ticks, strict=True) for _ in range(counts[z] - t))
        if len(a) < len(b) or a <= b:
            yield a, b


def check(obj, root_data=None, modulus=None):
    need(
        type(obj) is dict
        and set(obj) == {"format", "summary", "witnesses"}
        and obj["format"] == "common-weight-v1",
        "format",
    )
    report = obj["summary"]
    need(
        type(report) is dict
        and set(report)
        == {
            "roots",
            "gamma",
            "cells",
            "splits",
            "selected",
            "F",
            "G",
            "unique",
            "optimal_cost",
            "max_factor_above_optimum",
        },
        "summary fields",
    )
    need(type(report["roots"]) is list, "roots")
    roots = list(map(q, report["roots"]))
    gamma = q(report["gamma"])
    n = integer(report["cells"])
    m = len(roots)
    need(0 < m <= n and gamma >= 0 and roots == sorted(roots), "instance")
    if root_data is not None:
        need(sorted(map(external, root_data)) == roots, "different roots")
    if modulus is not None:
        need(external(modulus) == gamma, "different modulus")
    denominator = lcm(n, *(r.denominator for r in roots))
    stride = 2 * denominator // n
    x = [stride * i - denominator for i in range(n + 1)]
    poly = [1]
    for z in roots:
        poly = multiply(poly, -z, 1)

    # Evaluate P on all mesh points independently by Horner's rule.
    def at(j):
        numerator = 0
        t = F(x[j], denominator)
        for v in reversed(poly):
            numerator = numerator * t + v
        return abs(numerator)

    values = list(map(at, range(n + 1)))
    derivative = sum(abs(v) * j * (j - 1) for j, v in enumerate(poly))
    loss = derivative / (2 * n * n)
    need(type(loss) is F, "rational interpolation bound")
    beta = n * gamma.denominator
    distances = [beta + 2 * gamma.numerator * j for j in range(n + 1)]
    rows = obj["witnesses"]
    need(type(rows) is list and integer(report["splits"]) == len(rows) > 0, "split count")
    expected = set(inventories(roots))
    need(len(expected) == len(rows), "missing partitions")
    costs = []
    for row in rows:
        need(type(row) is dict and set(row) == {"F", "G", "first", "second"}, "split fields")
        need(type(row["F"]) is list and type(row["G"]) is list, "root groups")
        a = tuple(map(q, row["F"]))
        b = tuple(map(q, row["G"]))
        need((a, b) in expected, "missing, duplicated or incorrect factorization")
        expected.remove((a, b))
        if a == b:
            need(
                row["first"] == row["second"] == {"identity": True}
                and row["first"]["identity"] is True
                and row["second"]["identity"] is True,
                "square identity",
            )
            costs.append((F(1), F(1)))
            continue
        lower = upper = F(1)
        for group, proof in ((a, row["first"]), (b, row["second"])):
            need(type(proof) is dict and set(proof) == {"lo", "hi", "x", "y"}, "norm fields")
            lo, hi = q(proof["lo"]), q(proof["hi"])
            i = integer(proof["x"])
            need(0 < lo <= hi and 0 <= i <= n, "norm or node range")
            yi = proof["y"]
            need(type(yi) is list and len(yi) == n, "cell witnesses")
            E = max(v * beta / distances[abs(i - j)] for j, v in enumerate(values)) + loss
            point = F(x[i], denominator)
            actual = prod((point - r for r in group), start=F(1))
            need(lo * E <= actual**2, "invalid lower bound")
            offsets = [int(z * denominator) for z in group]
            d = 1 + 2 * len(group)
            scale = factorial(d)
            # Degree-d Bernstein coefficient j from ordinary monomial coefficients.
            change = [
                [comb(j, t) * (scale // comb(d, t)) for t in range(j + 1)] for j in range(d + 1)
            ]
            xfactor = denominator ** (d - 1)
            for k, w in enumerate(yi):
                w = integer(w)
                need(0 <= w <= n and values[w] > 0, "invalid envelope witness")
                v = distances[abs(k - w)]
                coeff = [v, distances[abs(k + 1 - w)] - v]
                for z in offsets * 2:
                    coeff = multiply(coeff, x[k] - z, stride)
                roof = hi * values[w] * (xfactor * beta * scale)
                for line in change:
                    numerator = sum(coeff[t] * v for t, v in enumerate(line))
                    need(
                        numerator * roof.denominator <= roof.numerator,
                        "invalid cell upper bound",
                    )
            lower *= lo
            upper *= hi
        costs.append((lower, upper))
    need(not expected, "incomplete enumeration")
    selected = integer(report["selected"])
    need(0 <= selected < len(rows), "selected")
    need(all(report[v] == rows[selected][v] for v in ("F", "G")), "displayed factorization")
    low = max(F(1), min(z for z, w in costs))
    high = costs[selected][1]
    need(low <= high == min(y for x, y in costs), "chosen split")
    definite = all(j == selected or w > high for j, (w, v) in enumerate(costs))
    need(report["unique"] is definite, "uncertified uniqueness")
    endpoints = report["optimal_cost"]
    need(type(endpoints) is list and len(endpoints) == 2, "cost interval")
    lo, hi = map(decimal, endpoints)
    need(0 <= lo <= hi and lo**2 <= low <= high <= hi**2, "cost digits")
    ratio = decimal(report["max_factor_above_optimum"], ratio=True)
    need(ratio >= 1 and (definite or ratio**2 * low >= high), "cost ratio")
    return low, high, definite


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="+")
    parser.add_argument("--roots", help="comma-separated rational root list")
    parser.add_argument("--gamma", help="expected gamma")
    args = parser.parse_args()
    try:
        roots = args.roots.split(",") if args.roots is not None else None
        for name in args.files:
            obj = json.loads(name.read_text(encoding="utf-8"), object_pairs_hook=unique)
            low, high, proven = check(obj, roots, args.gamma)
            print(
                name, "verified", obj["summary"]["optimal_cost"], "unique", proven, flush=True
            )
    except (TypeError, KeyError, ValueError, OSError, ZeroDivisionError, IndexError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
