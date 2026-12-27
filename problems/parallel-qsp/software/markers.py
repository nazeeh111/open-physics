#!/usr/bin/env python3
"""Propose a minimum set of sampling markers and verify a continuum certificate."""

from argparse import ArgumentParser
from math import cos, e, pi, prod, sqrt
from pathlib import Path

from markers_check import check, instance
from solve import save
from verify import read, require


def greedy(rows, slack):
    """Interval stabbing, returning midpoints of feasible group intersections."""
    groups = []
    selected = []
    for a, b, x, r in rows:
        l, h = a + slack, b - slack
        if not groups or l > groups[-1][1]:
            groups.append([l, h])
            selected.append((x, r))
        else:
            groups[-1][0] = max(groups[-1][0], l)
    return [max(-1, min(1, (l + h) / 2)) for l, h in groups], selected


def propose(B, z, core, n):
    m = 1 << (core["job"]["accuracy"] + 4 * len(z) + 20)
    value = e**2 * core["job"]["whole"][0] / m
    sites = [(x / B, (y / B) ** 2) for x, y in z]
    rows = []
    for j in range(n + 1):
        x = cos(pi * j / n)
        d = [(x - a) ** 2 + b for a, b in sites]
        l, h = 0.0, 1.0
        for _ in range(56):
            t = (l + h) / 2
            if prod(q + t for q in d) < value:
                l = t
            else:
                h = t
        r = sqrt(min(d) + h)
        rows.append((x - r, x + r, x, r))
    rows.sort(key=lambda t: t[1])
    p, w = greedy(rows, 0)
    lo, hi = 0, min(r for _, _, _, r in rows)
    for _ in range(35):
        g = (lo + hi) / 2
        y, _ = greedy(rows, g)
        if len(y) > len(p):
            hi = g
        else:
            lo = g
    p, _ = greedy(rows, lo * 0.96)
    return dict(
        format="pqsp-markers-1",
        B=B,
        polynomial=core["polynomial"],
        points=[round(a * B) for a in p],
        witness=[[round(a * B), round((r + 1e-8) * B)] for a, r in w],
    )


def solve(core, path, expected=None):
    path = Path(path)
    if path.exists():
        return check(core, read(path), expected, True)
    B, z, _, _ = instance(core, expected)
    failure = None
    for n in (256, 1024, 4096, 16384):
        doc = propose(B, z, core, n)
        try:
            result = check(core, doc, expected, True)
        except ValueError as err:
            failure = err
            continue
        save(doc, path)
        return result
    raise ArithmeticError("unresolved marker count") from failure


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("instance", type=Path)
    p.add_argument("proof", type=Path)
    p.add_argument("--input", type=Path)
    args = p.parse_args()
    require(
        all(
            t is None or t.resolve() != args.proof.resolve()
            for t in (args.input, args.instance)
        ),
        "distinct paths required",
    )
    data = read(args.instance)
    print(
        solve(
            data.get("core", data), args.proof, read(args.input) if args.input else None
        )
    )


if __name__ == "__main__":
    main()
