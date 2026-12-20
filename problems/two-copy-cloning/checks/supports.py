"""Verify the integer certificates for restricted address supports.

Usage: python3 -IB supports.py. Only the standard library is used.
All coefficients in the data are signed integers, in ascending powers.
"""

from __future__ import annotations

import json
from itertools import product
from fractions import Fraction as Q
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
I = range(4)
EYE = [[int(i == j) for j in I] for i in I]
A, B, C, D = EYE
V = [
    [1, 1, 0, 0],
    [1, -1, 0, 0],
    [0, 0, 1, 1],
    [0, 0, 1, -1],
    [1, 0, 1, 0],
    [1, 0, -1, 0],
    [0, 1, 0, 1],
    [0, 1, 0, -1],
]
RIGHT = [
    EYE,
    [[0, 0, 1, 0], [0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0]],
    [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, -1, 0], [0, 0, 0, -1]],
]


def dot(u, v):
    return sum(x * y for x, y in zip(u, v, strict=True))


def matrix(n):
    return [[0] * n for _ in range(n)]


def value(row, z):
    v = 0
    for a in reversed(row):
        v = z * v + int(a)
    return v


def coordinates(mode):
    left = [EYE] * 4
    if mode == "M":
        left += [[V[4], B, D], [V[5], B, D]]
    elif mode == "P":
        left += [[V[4], B, D], [V[5]]]
    elif mode == "S":
        left += [EYE]
    elif mode == "D":
        left += [[V[4], B], [V[5]], [D], [D]]
    else:
        raise ValueError("unknown sector")
    return [
        (i, u, v)
        for i, rows in enumerate(left)
        for u in rows
        for v in (rows if mode == "D" else EYE)
    ]


def unpack(rows, size, d, z):
    order = set()
    ans = {}
    for row in rows:
        assert len(row) == size + d + 1
        key = tuple(row[:size])
        assert all(type(i) is int for i in key)
        assert key not in order
        order.add(key)
        assert all(str(int(x)) == x for x in row[size:])
        ans[key] = value(row[size:], z)
    return ans


def charges(data, d, z):
    base = unpack(data["charges"], 5, d, z)
    for side, i, j, a, b in base:
        assert side in (0, 1) and 0 <= i < j < 8 and i // 4 == j // 4
        assert a in I and b in I
    return base


def split(data, mode, degree, z):
    H = matrix(52)
    T = matrix(12)
    for (i, j), q in unpack(data["pairs"], 2, degree, z).items():
        assert 0 <= i <= j < 52
        assert mode != "P" or not (48 <= i < 51 and j == 51)
        H[i][j] = H[j][i] = q
    for (i, j), q in unpack(data["joint"], 2, degree, z).items():
        assert 0 <= i < j < 12 and i % 4 != j % 4
        T[i][j] = T[j][i] = q
    return H, T


def test_tables(data):
    a, b = data["sectors"]

    def right(sector):
        return [u for u in sector["charges"] if u[0] == 1]

    assert right(a) == right(b)
    assert a["joint"] == b["joint"]


def lift(mode):
    # W maps the 80 local coefficients to 52 four-component rows.
    right = []
    for T in RIGHT:
        for i in range(16):
            right.append([(i * 4 + j, [T[k][j] for k in I]) for j in I])
    for u in range(4):
        right.append([(64 + u * 4 + j, EYE[j]) for j in I])
    S = (
        [list(range(51)), list(range(48)) + [51]]
        if mode == "P"
        else [list(range(52)), list(range(48))]
    )
    return right, S


def mixed_lift(on_left):
    """Rows of the two auxiliary tests for the overlapping subspaces."""
    O = [0] * 4
    P = [O, B, O, D]
    maps = (
        [P, [O, B, O, [0, 0, 0, -1]], [O, A, O, O], [O, O, O, C]]
        if on_left
        else [
            EYE,
            [A, [0, -1, 0, 0], C, [0, 0, 0, -1]],
            RIGHT[1],
            RIGHT[2],
            [C, O, [-1, 0, 0, 0], O],
            [A, [0, -1, 0, 0], [0, 0, -1, 0], D],
        ]
    )
    size = len(maps) * 16
    W = [[] for _ in range(size + 8)]
    for index, (i, u, v) in enumerate(coordinates("M")):
        if on_left:
            u, v = v, u
        for m, H in enumerate(maps if i < 4 else [P if on_left else EYE]):
            offset = 16 * m + 4 * i if i < 4 else size + 4 * (i - 4)
            for h in I:
                if u[h]:
                    W[offset + h].append((index, [u[h] * dot(a, v) for a in H]))
    return size, W


def mixed_matrices(spec, z, L):
    R, _ = spec["variable"]
    d = spec["degree"]
    out = [L]
    for side in ["right", "left"]:
        data = spec[side]
        size, W = mixed_lift(side == "left")
        H = matrix(size + 8)
        for (i, j), a in unpack(data["pairs"], 2, d, z).items():
            assert 0 <= i <= j < size + 8 and not (size <= i < size + 4 <= j)
            H[i][j] = H[j][i] = R**2 * a
        for i, u in enumerate(W):
            for j, v in enumerate(W):
                if H[i][j]:
                    for (p, x), (q, y) in product(u, v):
                        L[p][q] -= H[i][j] * dot(x, y)
        for flag in (0, 1):
            Y = EYE if side == "left" else [V[4 + flag], B, D]
            T = [[(i, 1)] for i in range(size)] + [
                [(size + 4 * flag + i, a) for i, a in enumerate(u) if a] for u in Y
            ]
            J = [
                [sum(a * b * H[i][j] for (i, a), (j, b) in product(u, v)) for v in T]
                for u in T
            ]
            for (i, j), a in unpack(data["joint"], 2, d, z).items():
                assert 0 <= i < j < size // 4 and i % 4 != j % 4
                for h in I:
                    J[4 * i + h][4 * j + h] += (1 - 2 * flag) * R**2 * a
                    J[4 * j + h][4 * i + h] += (1 - 2 * flag) * R**2 * a
            out.append(J)
    return out


def mixed_vectors(R, num):
    out = [[], [], [], [], []]
    for k, x, y in product(range(2), repeat=3):
        col = []
        for i, u, v in coordinates("M"):
            factor = int(i // 2 == k or i == 4) + (1 - 2 * k) * int(i == 5)
            h = R * dot(V[i], u) * dot(V[i], v)
            if i == 2 * k + x:
                h += 2 * num * u[2 - 2 * k] * v[2 - 2 * k]
            if i == 4 + y:
                h += 2 * num * u[1 + 2 * k] * v[1 + 2 * k]
            assert h % dot(u, u) == 0
            col.append(factor * h // dot(u, u))
        out[0].append(col)
        for side in (0, 1):
            size, W = mixed_lift(side)
            for flag in (0, 1):
                dirs = ([A, C] if side else [V[flag + 4]]) + [B if k else D]
                if flag == y:
                    dirs.append(D if k else B)
                for v in dirs:
                    q = [sum(col[p] * dot(a, v) for p, a in row) for row in W]
                    off = size + 4 * flag
                    Y = q[off : off + 4]
                    if not side:
                        assert Y[0] == (1 - 2 * flag) * Y[2]
                        Y = [Y[0], Y[1], Y[3]]
                    c = q[:size] + Y
                    if any(c):
                        out[1 + 2 * side + flag].append(c)
    return out


def assembly(mode, spec, z):
    R, C0 = spec["variable"]
    num = z + C0
    den = int(spec["denominator"])
    assert den > 0 and R > 0
    d = spec["degree"]
    data = spec if mode == "M" else spec["sectors"][int(mode == "S")]
    M = charges(data, d, z)
    rows = coordinates(mode)
    n = len(rows)
    L = matrix(n)
    for p, (i, a, b) in enumerate(rows):
        for q in range(p, n):
            j, c, v = rows[q]
            ac, bv = dot(a, c), dot(b, v)
            norm = ac * bv if i == j else 0
            overlap = ac * bv * dot(V[i], V[j]) if i < 4 <= j else 0
            pay = dot(V[i], a) * dot(V[j], c) * bv + dot(V[i], b) * dot(V[j], v) * ac
            e = (
                16 * R * R * norm
                - 16 * num * R * overlap
                - (2 * R * R - num * R - num * num) * pay
            )
            total = den * e
            if i < j and i // 4 == j // 4:
                total += (
                    R
                    * R
                    * sum(
                        bv * a[h] * c[k] * M.get((0, i, j, h, k), 0)
                        + ac * b[h] * v[k] * M.get((1, i, j, h, k), 0)
                        for h, k in product(I, repeat=2)
                    )
                )
            L[p][q] = L[q][p] = total
    if mode == "D":
        assert not data["pairs"] and not data["joint"]
        return [L]
    if mode == "M":
        return mixed_matrices(spec, z, L)
    H, T = split(data, mode, d, z)
    W, subsets = lift(mode)
    for i, u in enumerate(W):
        for j, v in enumerate(W):
            if H[i][j]:
                for (p, x), (q, y) in product(u, v):
                    L[p][q] -= R * R * H[i][j] * dot(x, y)
    result = [L]
    for flag, S in enumerate(subsets):
        J = [
            [
                R
                * R
                * (
                    H[i][j]
                    + (
                        T[i // 4][j // 4]
                        if flag and i < 48 and j < 48 and i % 4 == j % 4
                        else 0
                    )
                )
                for j in S
            ]
            for i in S
        ]
        result.append(J)
    return result


def null_vectors(mode, spec, z):
    R, C0 = spec["variable"]
    num = C0 + z
    if mode == "M":
        return mixed_vectors(R, num)
    if mode == "S":
        return [[], [], []]
    ideals = []
    for k in [0] if mode == "D" else [0, 1]:
        for weak in (0, 1):
            col = []
            for i, u, v in coordinates(mode):
                factor = int(i // 2 == k or i == 4) + (1 - 2 * k) * int(i == 5)
                x = factor * R * dot(V[i], u) * dot(V[i], v)
                if i == 2 * k + weak:
                    x += 2 * num * u[2 - 2 * k] * v[2 - 2 * k]
                if i == 4:
                    x += 2 * num * u[1 + 2 * k] * v[1 + 2 * k]
                d = dot(u, u) * dot(v, v)
                assert x % d == 0
                col.append(x // d)
            ideals.append(col)
    if mode == "D":
        return [ideals]
    W, subsets = lift(mode)
    result = [ideals, [], []]
    for j, col in enumerate(ideals):
        for h, cols in enumerate([[V[4], B, D], [V[5], D if j < 2 else B]]):
            for v in cols:
                vec = [sum(dot(a, v) * col[k] for k, a in W[i]) for i in subsets[h]]
                if any(vec):
                    result[h + 1].append(vec)
    return result


def times_linear(x, a, b):
    y = [0] * (len(x) + 1)
    for k, h in enumerate(x):
        y[k] += a * h
        y[k + 1] += b * h
    return y


def weights(d, a, b):
    """Coefficients of d! times the homogeneous Lagrange polynomials."""
    m = []
    for i in range(d + 1):
        col = [(-1) ** (d - i) * comb(d, i)]
        for j in range(d + 1):
            if i != j:
                col = times_linear(col, a - j, b - j)
        m.append(col)
    return list(zip(*m))


def positive(A, den, G, margin, precision=40):
    """Round down and subtract a bound on the absolute row sum of the error."""
    n = len(G)
    keep = range(n)
    scale = 1 << precision
    H = [
        [
            ((A[i][j] * margin - den * G[i] * (i == j)) * scale) // (margin * den)
            - n * (i == j)
            for j in keep
        ]
        for i in keep
    ]
    pivots = []
    for k in range(n):
        p = H[k][k]
        if p <= 0:
            raise ArithmeticError(f"nonpositive pivot {k} equal to {p}")
        pivots.append(p)
        for i in range(k + 1, n):
            v = H[i][k]
            if v:
                for j in range(k + 1, i + 1):
                    H[i][j] -= (v * H[j][k]) // p
            H[i][i] -= n - k - 1
    return min(pivots)


def prepared(mode, spec, z):
    mats = assembly(mode, spec, z)
    vectors = null_vectors(mode, spec, z)
    scale = int(spec["denominator"])
    for j, (H, K) in enumerate(zip(mats, vectors, strict=True)):
        assert H == [list(row) for row in zip(*H)]
        for v in K:
            assert len(v) == len(H) and all(dot(row, v) == 0 for row in H)
        G = (
            [dot(a, a) * dot(b, b) for _, a, b in coordinates(mode)]
            if not j
            else [1] * len(H)
        )
        for v in K:
            t = [(k, x * g) for k, (x, g) in enumerate(zip(v, G, strict=True)) if x]
            for i, x in t:
                for l, y in t:
                    H[i][l] += scale * x * y
    return mats


def verify(mode, spec):
    R, C0 = spec["variable"]
    a, b = spec["range"]
    d = spec["degree"]
    assert d == (2 if mode == "D" else 3)
    assert [R, C0, a, b] == [200, 77, -2, 1] and spec["margin"] > 0
    assert spec["margin"] == (16 if mode == "D" else 125)
    if mode in ("P", "S"):
        test_tables(spec)
    values = [prepared(mode, spec, z) for z in range(d + 2)]
    # Use homogeneous controls for each half of the interval.
    half = Q(a + b, 2)
    rows = []
    for lo, hi in [(a, half), (half, b)]:
        for r in weights(d, lo, hi):
            exact = [Q(w * 2**d) for w in r]
            assert all(w.denominator == 1 for w in exact)
            rows.append([w.numerator for w in exact])
    out = []
    for j, H0 in enumerate(values[0]):
        n = len(H0)
        G = [dot(x, x) * dot(y, y) for _, x, y in coordinates(mode)] if not j else [1] * n
        m = spec["margin"] if not j else 100000
        pivots = []
        for row in rows:
            den = sum(row) * int(spec["denominator"]) * R**2
            assert den > 0
            H = [
                [sum(w * values[k][j][i][l] for k, w in enumerate(row)) for l in range(n)]
                for i in range(n)
            ]
            pivots.append(positive(H, den, G, m))
        out.append((n, pivots))
    return out


def load():
    return json.loads((HERE / "supports.json").read_bytes())


def main():
    if not __debug__:
        raise ValueError("Enable assertions")
    data = load()
    data["mixed"] = json.loads((HERE / "overlap.json").read_bytes())
    for k, modes in [("mixed", ["M"]), ("binary", ["P", "S"]), ("four", ["D"])]:
        spec = data[k]
        R, C0 = spec["variable"]
        l, h = [Q(z + C0, R) for z in spec["range"]]
        assert 0 < l < h < 1
        print(k, "interval", l, h, "degree", spec["degree"], flush=True)
        for mode in modes:
            checks = verify(mode, spec)
            print(mode, "orders and minimum pivots", checks, flush=True)
    print("All null vector identities and matrix bounds passed.")


if __name__ == "__main__":
    main()
