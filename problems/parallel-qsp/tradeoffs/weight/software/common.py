"""Certify balanced costs for every log weight of modulus log(1+gamma*t).

Real rational root lists, including repeated entries. Exact integer and rational
bounds on the continuous interval. Repeated runs at larger meshes may be used to
separate optimal and suboptimal bins. No floating point comparisons.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations
from json import dumps, loads
from math import comb, isqrt, lcm, prod
from pathlib import Path


def number(x):
    if type(x) not in (int, str, Q):
        raise ValueError("give integer, fraction or quoted decimal")
    return Q(x)


def conv(p, r):
    out = [0] * (len(p) + len(r) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(r):
            out[i + j] += a * b
    return out


def homogeneous(roots, a, b):
    # Coefficients in u=1-t,v=t with X=u*a+v*b and X-z=u*(a-z)+v*(b-z).
    row = [1]
    for z in roots:
        row = conv(row, (a - z, b - z))
    return row


def data(roots, gamma, n):
    # At node x_i use common denominator d for positions, v for the kernel.
    m = len(roots)
    d = n * lcm(*(z.denominator for z in roots))
    pts = [(2 * i - n) * (d // n) for i in range(n + 1)]
    zlist = [int(z * d) for z in roots]
    p = [abs(prod(x - z for z in zlist)) for x in pts]
    v = n * gamma.denominator
    den = [v + 2 * j * gamma.numerator for j in range(n + 1)]
    nodes = []
    for i in range(n + 1):
        winner = 0
        best = 0
        divisor = 1
        for j, c in enumerate(p):
            b = den[abs(i - j)]
            if c * divisor > best * b:
                best, divisor, winner = c, b, j
        if best == 0:
            raise ArithmeticError("mesh misses all nonzero values")
        nodes.append(winner)
    # P(x)=sum row[j] x^j. Global second derivative bound on [-1,1].
    row = [1]
    for z in roots:
        row = conv(row, (-z, Q(1)))
    err = sum((abs(c) * j * (j - 1) for j, c in enumerate(row)), Q(0)) / (2 * n * n)
    estimates = [Q(p[j] * v, den[abs(i - j)] * d**m) + err for i, j in enumerate(nodes)]
    return m, d, pts, p, v, den, nodes, estimates


def bound(group, cache):
    """Squared factor norm. Lower by the nodes, upper by Bernstein controls."""
    m, d, x, p, v, den, nodes, upper = cache
    roots = [int(d * z) for z in group]
    n = len(x) - 1
    deg = 2 * len(group)
    scale = d**deg
    low, i = max(
        (Q(prod(t - z for z in roots) ** 2, scale) / upper[i], i) for i, t in enumerate(x)
    )
    choose = [comb(deg + 1, k) for k in range(deg + 2)]
    high = Q(0)
    cells = []
    for k in range(n):
        row = homogeneous(roots, x[k], x[k + 1])
        square = conv(row, row)
        trials = []
        for j in sorted(set(nodes[k : k + 2])):
            linear = [den[abs(z - j)] for z in (k, k + 1)]
            coeff = conv(square, linear)
            a, b = 0, 1
            for w, c in zip(coeff, choose, strict=True):
                if w * b > c * a:
                    a, b = w, c
            trials.append((Q(a * d**m, b * scale * v * p[j]), j))
        value, winning = min(trials)
        high = max(value, high)
        cells.append(winning)
    if not 0 < low <= high:
        raise ArithmeticError("invalid norm enclosure")
    return {"lo": str(low), "hi": str(high), "x": i, "y": cells}


def partitions(roots):
    """All distinct unordered pairs of sorted root sublists."""
    m = len(roots)
    used = set()
    for part in combinations(range(m), m // 2):
        F = tuple(roots[j] for j in part)
        G = tuple(roots[j] for j in range(m) if j not in part)
        if (F, G) not in used and (G, F) not in used:
            yield F, G
            used.add((F, G))


def box(a, b, digits=7):
    scale = 10**digits
    l = isqrt((a * scale**2) // 1)
    u = isqrt((b * scale**2) // 1)
    if u * u < b * scale**2:
        u += 1

    def show(z):
        return f"{z // scale}.{z % scale:0{digits}d}"

    return [show(l), show(u)]


def solve(roots, gamma, n):
    roots = sorted(map(number, roots))
    gamma = number(gamma)
    if type(n) is not int or not roots or n < len(roots) or gamma < 0:
        raise ValueError("require gamma >= 0 and cells >= positive root count")
    cache = data(roots, gamma, n)
    factors = []
    rows = []
    for F, G in partitions(roots):
        if F == G:
            A = B = {"identity": True}
            lo = hi = Q(1)
        else:
            A = bound(F, cache)
            B = bound(G, cache)
            lo = Q(A["lo"]) * Q(B["lo"])
            hi = Q(A["hi"]) * Q(B["hi"])
        factors.append(
            {"F": list(map(str, F)), "G": list(map(str, G)), "first": A, "second": B}
        )
        rows.append((lo, hi))
    best = min(range(len(rows)), key=lambda i: rows[i][1])
    high = rows[best][1]
    low = max(Q(1), min(a for a, b in rows))
    unique = all(i == best or a > high for i, (a, b) in enumerate(rows))
    summary = {
        "gamma": str(gamma),
        "cells": n,
        "roots": list(map(str, roots)),
        "splits": len(rows),
        "selected": best,
        "F": factors[best]["F"],
        "G": factors[best]["G"],
        "unique": unique,
        "optimal_cost": box(low, high),
        "max_factor_above_optimum": "1" if unique else box(Q(1), high / low)[1],
    }
    return {"format": "common-weight-v1", "summary": summary, "witnesses": factors}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--roots", required=True, help="comma-separated rational roots including multiplicities"
    )
    parser.add_argument("--gamma", default="1")
    parser.add_argument("--cells", type=int, default=256)
    parser.add_argument(
        "--save", type=Path, help="write a new certificate, preserving existing files"
    )
    args = parser.parse_args()
    try:
        obj = solve(args.roots.split(","), args.gamma, args.cells)
        if args.save:
            with args.save.open("x", encoding="utf-8") as f:
                f.write(dumps(obj, separators=(",", ":")) + "\n")
            if loads(args.save.read_text()) != obj:
                raise ValueError("readback failed")
        print(dumps(obj["summary"], indent=2))
    except (ValueError, ZeroDivisionError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
