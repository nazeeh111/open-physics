#!/usr/bin/env python3
"""Verify the rational certificate in Two assigned directions.

Use the two verbatim integer lists in the article itself. The check constructs
the six Gram matrices, the four address matrices and every quadratic form
before the kernel reduction. All positivity decisions use integer arithmetic.
Designed for Python 3.10+ with no extra packages.
"""

import re
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, lcm
from pathlib import Path

E = range(4)
XU = [2, 3]
M = 10**6
LEFT, RIGHT = 380, 390
LOW, HIGH = F(19, 50), F(39, 100)
LOSS = F(1, 10**6)


def read(path):
    text = Path(path).read_text(encoding="utf-8")
    data = re.findall(r"\\begin\{verbatim\}\s*([-0-9\s]+)\\end\{verbatim\}", text)
    assert len(data) == 2
    rows = {
        k: [int(x) for x in v.split()] for k, v in zip((LEFT, RIGHT), data, strict=True)
    }
    assert all(len(row) == 124 for row in rows.values())
    return rows


def matrix(n, entry):
    return [[entry(i, j) for j in range(n)] for i in range(n)]


def rotate(Z):
    return matrix(
        4,
        lambda i, j: sum(
            F((-1) ** (i * x + j * y), 2) * Z[2 * (i // 2) + x][2 * (j // 2) + y]
            for x, y in product(range(2), repeat=2)
        ),
    )


def tags():
    """Visit the independent entries of the six lower triangles."""
    for j, p in product(range(2), range(3)):
        for r in range(6 + j):
            for c in range(r + 1):
                if j == 1 and p == 0 and r < 5:
                    continue
                if j == 0 and p == 0 and (r, c) == (2, 0):
                    continue
                if j == 0 and p < 2 and ((r in [3, 4]) != (c in [3, 4])):
                    continue
                yield j, p, r, c


def build(t, weights):
    """Read the interpolated list and compute the common second moment."""
    x = (1000 * t - LEFT) / (RIGHT - LEFT)
    row = [
        (a + (b - a) * x) / M
        for a, b in zip(weights[LEFT], weights[RIGHT], strict=True)
    ]
    D = {
        (h, p): matrix(6 + h, lambda i, j: F(0)) for h, p in product(range(2), range(3))
    }
    for (h, p, r, c), v in zip(tags(), row[9:], strict=True):
        D[h, p][c][r] = D[h, p][r][c] = v
    D[0, 0][0][2] = D[0, 0][2][0] = 1 + D[0, 1][0][2]
    H = matrix(
        5,
        lambda i, j: (
            sum(D[0, p][i][j] for p in range(3)) if (i < 3) == (j < 3) else F(0)
        ),
    )
    for i, j in product(range(5), repeat=2):
        D[1, 0][i][j] = H[i][j] - D[1, 1][i][j] - D[1, 2][i][j]
    assert len(list(tags())) == 115
    for i, j in product(range(5), repeat=2):
        for label in E:
            avg = F(0)
            for p in E:
                sign = (-1) ** (label + (p if label < 2 and p >= 2 else 0))
                factor = (sign if i >= 3 else 1) * (sign if j >= 3 else 1)
                avg += (
                    F(factor, 1 if p < 2 else 2) * D[int(label >= 2), min(2, p)][i][j]
                )
            assert avg == H[i][j]
    a = 1 / t
    lam = (2 - t - t * t) / (4 * t)
    A0 = D[0, 0][0][0] + D[0, 1][0][0]
    A1 = D[0, 0][0][1] + D[0, 1][0][1]
    r = D[0, 2][0][4]
    v, m, k, p, n, x, y, z, b = row[:9]
    prices = [x, a - H[0][0], y, z, b]
    L = [
        [v + t - 1 - 2 * t * A1, 0, -v, 0],
        [0, 0, 0, 0],
        [-v, 0, v + 2 * t * (1 - t * A0 + A1), 0],
        [0, 0, 0, m],
    ]
    K = [
        [4 + p - t * k - 4 * t * r, 0, 2 * lam - p + 2 * t * r, 0],
        [0, k, 0, 0],
        [2 * lam - p + 2 * t * r, 0, p, 0],
        [0, 0, 0, n],
    ]
    J = rotate(K)
    C = rotate(L)

    def nc(i, j):
        assert i in XU
        d = 1 if i == 2 else -1
        h = 1 if j % 2 == 0 else -1
        return (
            {1: F(1, 2), 4: F(d, 2)}
            if j < 2
            else {0: t / 2, 1: F(-1, 2), 2: F(d * h, 2), 3: F(h, 2), 4: F(-d, 2)}
        )

    def mean(i, j):
        return (
            (i == j) * a
            - lam / 4
            - sum(
                s * H[o][r] * v
                for u in XU
                for o, s in nc(u, i).items()
                for r, v in nc(u, j).items()
            )
        )

    B = matrix(4, mean)
    Ls = [
        matrix(4, lambda i, j, r=r: 2 * B[i][j] - C[i][j] + r * J[i][j])
        for r in (1, -1)
    ] + [C, C]
    assert matrix(4, lambda i, j: sum(q[i][j] for q in Ls) / 4) == B
    return D, a, lam, prices, nc, Ls


def raw(h, s, t, weights, full=False):
    """Return the restriction of t times the form. With full=True return the full matrix and coordinate names."""
    D, a, lam, prices, nc, Ls = build(t, weights)
    keys = {}
    empty = (None, 0)

    def element(w, i, j):
        if i == j and s < 0:
            return empty
        if w < 4 and ((i < 2 and i != w) or (j < 2 and j != w) or w ^ i ^ j != h):
            return empty
        u = (w, min(i, j), max(i, j))
        return keys.setdefault(u, len(keys)), 1 if i <= j else s

    X = [matrix(4, lambda i, j, w=w: element(w, i, j)) for w in E]
    Z = matrix(4, lambda i, j: element(4, i, j))
    W = matrix(len(keys), lambda i, j: F(0))

    def put(u, v, k):
        i, q = u
        j, r = v
        if q * r:
            w = F(k * q * r, 2)
            W[i][j] += w
            W[j][i] += w

    for i, j, v in product(E, repeat=3):
        put(Z[i][j], Z[v][j], Ls[h ^ j][i][v])
    for w in E:
        z = X[w][w][h]
        for j in E:
            put(z, X[j][j][h], -lam)
            put(z, Z[j][h], -2 * lam)
        for i, j in product(E, repeat=2):
            u = X[w][i][j]
            put(u, u, a)
            put(u, Z[i][j], -4)
            if i < 2 or not u[1]:
                continue
            e = (5 if j == w else 0) if w < 2 else (5 if j == w else 6)
            for p in E:
                Q = D[int(w >= 2), min(p, 2)]
                sc = F(1, 2 if p >= 2 else 1)
                sg = (-1) ** (w + (p if p >= 2 and w < 2 else 0))
                put(u, u, -sc * Q[e][e])
                for r in E:
                    k = sum(
                        v * Q[e][m] * (sg if m >= 3 else 1) for m, v in nc(i, r).items()
                    )
                    put(u, Z[r][j ^ p], 4 * sc * k)
    for i, j in combinations(E, 2):
        for x in E:
            y = x ^ i ^ j
            if j < 2:
                q = 0 if x == i else 1
            elif i < 2:
                q = 2
            else:
                q = 3 if x == i else 4
            for r in E:
                put(X[i][x][r], X[j][y][r], 2 * prices[q])
    W = [[t * v for v in r] for r in W]
    assert W == list(map(list, zip(*W)))
    if full:
        return W, list(keys)
    if s == 1:
        n = [1, -1, 0, 0]
        for first in range(2 if h < 2 else 1):
            v = []
            for tag, i, j in keys:
                if tag == 4:
                    z = (1 + t * n[i] * n[j]) / 4 if h < 2 else n[i] * n[j]
                elif h >= 2:
                    z = 0
                elif i < 2:
                    z = 1
                elif tag == (first ^ h):
                    z = t / 2
                else:
                    z = 0
                v.append(z)
            for r, row in enumerate(W):
                err = sum(a * b for a, b in zip(row, v, strict=True))
                assert err == 0, (h, first, r, list(keys)[r], err, float(err))
        if h < 2:
            delset = {keys[h, h, h], keys[h ^ 1, 2, 3]}
        else:
            delset = {keys[4, 0, 0]}
    else:
        delset = set()
    return [
        [v for j, v in enumerate(row) if j not in delset]
        for i, row in enumerate(W)
        if i not in delset
    ]


def controls(z):
    """Degree-four Bernstein coefficients from samples at j/4, in increasing order of j."""
    C = []
    for j in range(5):
        c = [F(1)]
        for r in range(5):
            if r != j:
                c = [(4 * y - r * x) / (j - r) for x, y in zip(c + [F(0)], [F(0)] + c)]
        C.append(c)
    for r in range(5):
        w = [sum(c[i] * comb(r, i) / comb(4, i) for i in range(r + 1)) for c in C]
        yield matrix(
            len(z[0]),
            lambda i, j, w=w: sum(q * M[i][j] for q, M in zip(w, z, strict=True)),
        )


def pd(A, loss=F(0)):
    """Count positive pivots after subtracting loss times the identity."""
    D = lcm(loss.denominator, *(v.denominator for row in A for v in row))
    H = [
        [int((v - loss * (i == j)) * D) for j, v in enumerate(row)]
        for i, row in enumerate(A)
    ]
    piv = 1
    mins = []
    while H:
        a = H[0][0]
        assert a > 0, ("nonpositive pivot", len(H), a)
        mins.append(F(a, piv * D))
        B = []
        for row in H[1:]:
            q = []
            for v, z in zip(row[1:], H[0][1:], strict=True):
                x, r = divmod(a * v - row[0] * z, piv)
                assert r == 0
                q.append(x)
            B.append(q)
        piv, H = a, B
    return len(mins)


def check(weights):
    gram_count = 0
    for endpoint in (LOW, HIGH):
        for block in build(endpoint, weights)[0].values():
            gram_count += pd(block, LOSS)
    assert gram_count == 78
    print("Six affine Gram matrices at both endpoints", gram_count, "positive pivots")
    sizes = {(True, 1): 12, (True, -1): 7, (False, 1): 14, (False, -1): 9}
    count = 0
    for h, s in product(E, [1, -1]):

        def sample(x, h=h, s=s):
            return raw(h, s, LOW + x * (HIGH - LOW), weights)

        values = [sample(F(j, 4)) for j in range(5)]
        mid = sample(F(1, 5))
        out = list(controls(values))
        n = sizes[h < 2, s]
        assert len(out) == 5 and len(mid) == n
        assert (
            matrix(
                n,
                lambda i, j, out=out: (
                    sum(comb(4, k) * 4 ** (4 - k) * out[k][i][j] for k in range(5))
                    / 625
                ),
            )
            == mid
        )
        total = sum(pd(A, LOSS) for A in out)
        assert total == 5 * n
        count += total
        print("h", h, "sign", s, "order", n, "pivots", total)
    assert count == 420
    print("All 40 control matrices passed with margin", LOSS)
    return gram_count, count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--paper",
        type=Path,
        default=Path(__file__).resolve().parents[1] / "paper" / "directions.tex",
    )
    check(read(parser.parse_args().paper))
