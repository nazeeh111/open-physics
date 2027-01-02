"""Minimize the sum of periodic prefix delays, optionally fixing one prefix.

Use positive multiplicities in p. If quotas u are supplied, fix the counts
at time sum(u), which must be below the period. Returned delays are scaled
by the period. The grid search is intended for small periods.
"""
from argparse import ArgumentParser
from itertools import product
import json
from math import gcd

from words import delays


def options(p, t, r, u):
    """Construct a schedule if the scaled upper bounds are feasible."""
    d = sum(p)
    demand = []
    for s in range(d + 1):
        b = [max(0, (s * j - h + d - 1) // d) for j, h in zip(p, t)]
        if s == r and any(i > j for i, j in zip(b, u)):
            return None
        if s >= r:
            b = [max(i, j) for i, j in zip(b, u)]
        if sum(b) > s:
            return None
        demand.append(b if s < d else p)
    jobs = sorted((next(s for s in range(d + 1) if demand[s][j] >= i), j)
                  for j, c in enumerate(p) for i in range(1, c + 1))
    return tuple(j for s, j in jobs)


def optimal(p, u=None):
    p = tuple(p)
    if len(p) < 2 or any(type(x) is not int or x <= 0 for x in p):
        raise ValueError("At least two positive multiplicities required")
    u = tuple(u) if u is not None else (0,) * len(p)
    if len(u) != len(p) or any(type(x) is not int or x < 0 or x > y
                               for x, y in zip(u, p)):
        raise ValueError("Invalid prefix quotas")
    d, r = sum(p), sum(u)
    if r >= d:
        raise ValueError("The prefix length must be below the period")
    grid = [range(0, j * (d - j) + 1, gcd(j, d)) for j in p]
    best = None
    tested = 0
    for t in product(*grid):
        if best is not None and sum(t) >= best[0]:
            continue
        tested += 1
        w = options(p, t, r, u)
        if w is not None:
            if (tuple(w[:r].count(j) for j in range(len(p))) != u or
                    tuple(w.count(j) for j in range(len(p))) != p):
                raise ArithmeticError("Wrong quota")
            a = delays(w)
            if any(x > y for x, y in zip(a, t)):
                raise ArithmeticError("Violates delay bound")
            best = (sum(a), w, a)
    if best is None:
        raise ArithmeticError("Feasible inputs must admit a schedule")
    total, w, a = best
    return dict(period=d, scaled_sum=total, scaled_delays=a, word=w, tested=tested)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("counts", type=int, nargs="+")
    parser.add_argument("--prefix", type=int, nargs="+")
    args = parser.parse_args()
    print(json.dumps(optimal(args.counts, args.prefix), separators=(",", ":")))
