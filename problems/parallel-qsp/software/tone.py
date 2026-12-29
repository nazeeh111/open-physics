#!/usr/bin/env python3
"""Damped rational Chebyshev filters and finite trace contrasts for cos^4."""

from argparse import ArgumentParser
from decimal import Decimal, localcontext
from math import cos, pi, sin, sqrt
from pathlib import Path

from solve import save
from tone_check import B, G, W, check
from verify import read, require


def proposal(w):
    # Backward Bessel recurrence. The reader checks the resulting polynomial
    # by its ODE residual, without assuming accuracy of the numerical method.
    with localcontext() as ctx:
        ctx.prec = 72
        m = 2 * w + 200
        a = [Decimal(0)] * (m + 2)
        a[m] = Decimal(1)
        for j in range(m, 0, -1):
            a[j - 1] = 2 * j * a[j] / w - a[j + 1]
        den = a[0] + 2 * sum(a[2::2])
        c = [
            round((1 if j == 0 else 2 * (-1) ** (j // 2)) * a[j] * B / den)
            if j % 2 == 0
            else 0
            for j in range(m + 1)
        ]
    for j in range(w + 2 - w % 2, len(c), 2):
        if not c[j]:
            continue
        q = c[: j + 1]
        q[0] = B - sum(q[j] * (-1) ** (j // 2) for j in range(2, len(q), 2))
        dd = derivative(derivative(q))
        if G * sum(abs(u * w * w + v) for u, v in zip(q, dd, strict=True)) <= 2 * B:
            return q[::2]
    raise ArithmeticError("no acceptable truncation")


def derivative(c):
    d = [0] * (len(c) + 2)
    for j in range(len(c) - 1, 0, -1):
        d[j - 1] = d[j + 1] + 2 * j * c[j]
    d[0] //= 2
    return d[: len(c)]


def mask(t):
    return sin(pi * min(1, max(0, t)) / 2) ** 4


def contrast(n, b, w, harmonic):
    # Concentrate where the oscillation is faster than the serial budget.
    width = max(0.08, min(0.28, 2.8 / sqrt(w)))
    edge = 0.25 if harmonic == 4 else 0.20
    nodes = [(cos(2 * pi * j / n), sin(2 * pi * j / n)) for j in range(n // 4)]
    values = [
        mask((s - b / (2 * w)) / width)
        * mask(x / edge)
        * cos(harmonic * w * x)
        / sqrt(x)
        for x, s in nodes
    ]
    d = sum(values) / sum(x * x for x, _ in nodes)
    weights = [
        round(W * (a - d * x * x)) for (x, _), a in zip(nodes, values, strict=True)
    ]
    weights[0] -= sum(weights)
    return weights


def solve(w):
    require(type(w) is int and w >= 64, "use a positive integer frequency at least 64")
    c = proposal(w)
    b = 2 * len(c)
    n = 1 << (12 * b).bit_length()
    require(n <= 1 << 20, "grid beyond verifier limit")
    doc = {
        "format": "pqsp-tone-1",
        "frequency": w,
        "grid": n,
        "even": c,
        "duals": [contrast(n, b, w, h) for h in (2, 4)],
    }
    check(doc, w, False)
    return doc


def main():
    a = ArgumentParser(description=__doc__)
    a.add_argument("frequency", type=int)
    a.add_argument("output", type=Path)
    args = a.parse_args()
    if args.output.exists():
        check(read(args.output), args.frequency)
        print("Rechecked", args.output)
    else:
        save(solve(args.frequency), args.output)
        print("Wrote", args.output)


if __name__ == "__main__":
    main()
