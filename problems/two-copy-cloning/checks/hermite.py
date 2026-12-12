#!/usr/bin/env python3
"""Exact obstruction to replacing the resolvent by (15) in the full game.

Test four rational orthogonal gates on two output qubits and a private qubit.
The comparison form fails, yet the actual top eigenvalue is below 9.18.
Only integer operations and Fraction enter the proof.
"""

import json
from fractions import Fraction as F
from itertools import combinations
from math import lcm
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O")


def dot(a, b):
    return sum(u * v for u, v in zip(a, b, strict=True))


def act(M, v):
    return [dot(r, v) for r in M]


def gate(h, d, upper):
    """(h I + K)^(-1) (h I - K) diag(d) with skew K."""
    n = 8
    assert len(d) == n and all(k in [-1, 1] for k in d)
    K = [[0] * n for _ in range(n)]
    for (i, j), v in zip(combinations(range(n), 2), upper, strict=True):
        K[i][j] = v
        K[j][i] = -v
    rows = [
        [F(h * (i == j) + K[i][j]) for j in range(n)]
        + [F((h * (i == j) - K[i][j]) * d[j]) for j in range(n)]
        for i in range(n)
    ]
    for i in range(n):
        a = rows[i][i]
        assert a > 0
        p = [v / a for v in rows[i]]
        rows = [
            p if i == j else [x - r[i] * y for x, y in zip(r, p, strict=True)]
            for j, r in enumerate(rows)
        ]
    D = lcm(*(x.denominator for r in rows for x in r[n:]))
    U = [[int(v * D) for v in r[n:]] for r in rows]
    for i in range(n):
        for j in range(n):
            assert dot(U[i], U[j]) == D * D * (i == j)
    return D, U


def gram(data):
    (dw, W), (dx, X), (dy, Y), (dz, Z) = [
        gate(data["scale"], *g) for g in data["gates"]
    ]
    d = lcm(dw * dx, dy * dz)
    # Each local mixed gate is a pullback, with its tested wire first on input.
    # Columns of 2I_x are grouped here in order 00, 11, 01, 10.
    cols = []
    for x in range(4):
        for k in range(16):
            v = []
            for r in range(4):
                i, j = divmod(r, 2)
                for a in range(8):
                    for b in range(8):
                        if x == 0:
                            y = d * int(a == 2 * r + k % 2 and b == k // 2)
                        elif x == 1:
                            y = d * int(b == 2 * r + k % 2 and a == k // 2)
                        elif x == 2:
                            y = (
                                (d // (dw * dx))
                                * W[a][4 * i + k // 4]
                                * X[b][4 * j + k % 4]
                            )
                        else:
                            y = (
                                (d // (dy * dz))
                                * Y[a][4 * j + k // 4]
                                * Z[b][4 * i + k % 4]
                            )
                        v.append(y)
            cols.append(v)
    d = d * d
    G = [[dot(x, y) for y in cols] for x in cols]
    for i in range(64):
        for j in range(64):
            if i // 16 == j // 16:
                assert G[i][j] == 4 * d * (i == j)
        G[i][i] -= 4 * d
    return d, G


def check_pd(A, denom):
    """Enclose all Schur complements with outward-rounded integers."""
    unit = 2**160
    # Only the upper triangle is used. Store intervals in units of 1/unit.
    bounds = [[(x * unit // denom, -((-x * unit) // denom)) for x in r] for r in A]
    for i, row in enumerate(bounds):
        lo, hi = row[i]
        assert lo > 0
        for j in range(i + 1, len(A)):
            for k in range(j, len(A)):
                # The pivot is positive. Enclose x*y/pivot at all endpoints.
                quot = [(x * y, d) for x in row[j] for y in row[k] for d in (lo, hi)]
                low = min(u // d for u, d in quot)
                high = max(-((-u) // d) for u, d in quot)
                a, b = bounds[j][k]
                bounds[j][k] = a - high, b - low


def shifted(x):
    return x**3 - 2 * x * x - 17 * x + 2


def main():
    data = json.loads(Path(__file__).with_suffix(".json").read_text())
    d, G = gram(data)
    # G/d = [[E,B*],[B,M]] is the Gram matrix with the diagonal 4I removed.
    lo, hi = F(519704, 10**5), F(519705, 10**5)
    assert shifted(lo) < 0 < shifted(hi)
    v = data["vector"]
    E = [r[:32] for r in G[:32]]
    B = [r[:32] for r in G[32:]]
    M = [r[32:] for r in G[32:]]
    u = act(B, v)
    z = act(M, u)
    # Lower bound the Rayleigh quotient of E+B* J_s(M) B / D_s.
    a = F(dot(u, u), d**2)
    b = F(dot(u, z), d**3)
    c = F(dot(z, z), d**4)
    num = (lo**2 - 3) * a + min(lo * b, hi * b) + c
    assert num > 0
    lower = (F(dot(v, act(E, v)), d) + num / ((hi - 2) * (hi + 1) ** 2)) / dot(v, v)
    assert lower > F(5201, 1000) > hi
    print("Quadratic resolvent substitute exceeds 5.201, hence exceeds s.")
    assert F(518, 100) < lo
    check_pd(
        [
            [518 * d * (i == j) - 100 * t for j, t in enumerate(row)]
            for i, row in enumerate(G)
        ],
        100 * d,
    )
    print("The actual shifted Gram operator is strictly below 5.18 I.")


if __name__ == "__main__":
    main()
