"""Propose rational witnesses for Phi_m(t) by interpolating consecutive vertices."""

import json
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path

from profile_check import decimal, read, require, verify
from profile_curve import segments

DEN = 10**18


def allocate(alpha):
    """Round toward zero and equalize the two total masses by truncation."""
    units = [int(x * DEN) for x in alpha]
    excess = sum(units)
    for i, u in enumerate(units):
        if u * excess > 0:
            delta = (1 if u > 0 else -1) * min(abs(u), abs(excess))
            units[i] -= delta
            excess -= delta
    return [str(Q(u, DEN)) for u in units]


def probability(q, sign):
    units = [int(max(sign * x, 0) * DEN) for x in q]
    units[units.index(max(units))] += DEN - sum(units)
    return [str(Q(u, DEN)) for u in units]


def solve(m, t):
    require(type(t) is Q and t >= 0, "nonnegative rational budget required")
    pieces = segments(m)
    left, alpha = Q(0), (Q(0),) * m
    for piece in pieces:
        if t <= piece.t:
            weight = (t - left) / (piece.t - left)
            alpha = [
                (1 - weight) * a + weight * b for a, b in zip(alpha, piece.alpha, strict=True)
            ]
            q = piece.q
            break
        left, alpha = piece.t, piece.alpha
    else:
        q = [Q((-1) ** j * (1 if j in (0, m) else 2), m) for j in range(m + 1)]
    data = dict(
        m=m, t=str(t), alpha=allocate(alpha), p=probability(q, 1), n=probability(q, -1)
    )
    verify(m, t, data)
    return json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n"


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("m", type=int)
    cli.add_argument("budget", type=Q)
    cli.add_argument("output", type=Path)
    args = cli.parse_args()
    body = solve(args.m, args.budget)
    with args.output.open("x", encoding="ascii") as out:
        out.write(body)
    (point,) = read(args.m, args.output)
    require(point.t == args.budget, "wrong saved budget")
    print(f"Phi_{args.m}({point.t}) in [{decimal(point.lower)}, {decimal(point.upper)}]")


if __name__ == "__main__":
    main()
