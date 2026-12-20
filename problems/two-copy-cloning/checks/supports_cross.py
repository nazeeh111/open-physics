"""Independent expansion and determinants for the address restrictions.

Run with python3 -IBu supports_cross.py. The only input files are supports.json and overlap.json.
The main calculation builds a matrix by pairs of coordinates. Here we
start with individual address entries and add their contributions.
"""

import json
from math import gcd
from pathlib import Path
from itertools import product

HERE = Path(__file__).resolve().parent
R = 800
G = range(4)
U = [
    [1, 1, 0, 0],
    [1, -1, 0, 0],
    [0, 0, 1, 1],
    [0, 0, 1, -1],
    [1, 0, 1, 0],
    [1, 0, -1, 0],
    [0, 1, 0, 1],
    [0, 1, 0, -1],
]
CROSS = [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]


def integer_table(records, fields, degree, x):
    seen = set()
    for r in records:
        key = tuple(r[:fields])
        assert len(r) == degree + fields + 1 and key not in seen
        seen.add(key)
        q = sum(int(c) * x**i * 4 ** (degree - i) for i, c in enumerate(r[fields:]))
        yield key, q


def layout(mode):
    # A nonnegative integer u below 4 denotes unit vector u.
    # The integers 4 and 5 denote a+c and a-c.
    row = [G, G, G, G] + {
        "M": [(4, 1, 3), (5, 1, 3)],
        "P": [(4, 1, 3), (5,)],
        "S": [G],
        "D": [(4, 1), (5,), (3,), (3,)],
    }[mode]
    col = row if mode == "D" else [G] * len(row)
    return [(label, u, v) for label, (a, b) in enumerate(zip(row, col)) for u in a for v in b]


def entries(v):
    return [(v, 1)] if v < 4 else [(0, 1), (2, 1 if v == 4 else -1)]


def basis(mode):
    J = layout(mode)
    e = {(i, a, b): [] for i, a, b in product(range(8), G, G)}
    metric = []
    for p, (i, u, v) in enumerate(J):
        metric.append(len(entries(u)) * len(entries(v)))
        for (a, t), (b, y) in product(entries(u), entries(v)):
            e[i, a, b].append((p, t * y))
    return J, e, metric


def add(A, v, w, c, both=False):
    for i, a in v:
        for j, b in w:
            A[i][j] += c * a * b
            if both:
                A[j][i] += c * a * b


# Each tuple gives a signed coordinate. Indexing is one-based in these
# two tables. Zero represents an identically zero output coordinate.
RIGHT_MAPS = [
    (1, 2, 3, 4),
    (1, -2, 3, -4),
    (3, 0, 1, 0),
    (1, 2, -3, -4),
    (3, 0, -1, 0),
    (1, -2, -3, 4),
]
LEFT_MAPS = [(0, 2, 0, 4), (0, 2, 0, -4), (0, 1, 0, 0), (0, 0, 0, 3)]


def lift_mixed(H, e, doc, x):
    result = [H]
    for site, maps in [("right", RIGHT_MAPS), ("left", LEFT_MAPS)]:
        first = site == "right"
        W = []
        for i in range(4 * len(maps) + 2):
            if i < 4 * len(maps):
                f, k = maps[i // 4], i % 4
            else:
                f = RIGHT_MAPS[0] if first else LEFT_MAPS[0]
                k = 4 + i - 4 * len(maps)
            for a in G:
                v = []
                for entry in f:
                    b = abs(entry) - 1
                    row = (k, a, b) if first else (k, b, a)
                    v.append(
                        [] if not entry else [(p, q if entry > 0 else -q) for p, q in e[row]]
                    )
                W.append(v)
        n = 16 * len(maps)
        D = [[0 for _ in W] for _ in W]
        for (i, j), q in integer_table(doc[site]["pairs"], 2, 3, x):
            assert 0 <= i <= j < n + 8 and not (n <= i < n + 4 <= j)
            for a in G:
                add(H, W[i][a], W[j][a], -q * R**2, i != j)
            D[i][j] = D[j][i] = q * R**2
        for f in (0, 1):
            L = list(range(n)) + list(range(n + 4 * f, n + 4 * f + 4))
            K = [[D[i][j] for j in L] for i in L]
            for (i, j), q in integer_table(doc[site]["joint"], 2, 3, x):
                assert 0 <= i < j < n // 4 and i % 4 != j % 4
                for a in G:
                    K[4 * i + a][4 * j + a] += (1 - 2 * f) * q * R**2
                    K[4 * j + a][4 * i + a] += (1 - 2 * f) * q * R**2
            if first:
                for row in K:
                    row[n] += (1 - 2 * f) * row[n + 2]
                    del row[n + 2]
                K[n] = [u + (1 - 2 * f) * v for u, v in zip(K[n], K[n + 2])]
                del K[n + 2]
            result.append(K)
    return result


def mixed_kernels(A, k, y, out):
    for j, (first, maps) in enumerate([(True, RIGHT_MAPS), (False, LEFT_MAPS)]):
        for flag in (0, 1):
            directions = ([4 + flag] if first else [0, 2]) + [1 if k else 3]
            if y == flag:
                directions.append(3 if k else 1)
            for label in directions:
                w = [0] * 4
                for u, t in entries(label):
                    w[u] = t

                # Contracting the transformed rows against a direction
                # amounts to multiplying by the transpose of the map.
                def apply(f):
                    z = [0] * 4
                    for pos, a in zip(f, w):
                        if pos:
                            z[abs(pos) - 1] += a if pos > 0 else -a
                    return z

                col = []
                for f in maps:
                    z = apply(f)
                    for T in A[:4]:
                        for row in T:
                            col.append(sum(c * d for c, d in zip(row, z)))
                z = w if first else apply(LEFT_MAPS[0])
                p = [sum(c * d for c, d in zip(row, z)) for row in A[4 + flag]]
                if first:
                    del p[2]
                if any(col + p):
                    out[1 + 2 * j + flag].append(col + p)


def main_form(mode, doc, x):
    t = 308 + x
    d = doc["degree"]
    den = int(doc["denominator"]) * 4**d
    data = doc if mode == "M" else doc["sectors"][int(mode == "S")]
    J, e, G0 = basis(mode)
    H = [[0] * len(J) for _ in J]
    left, right = [[] for _ in G], [[] for _ in G]
    for (i, a, b), v in e.items():
        add(H, v, v, 16 * den * R**2)
        left[b].extend((k, q * U[i][a]) for k, q in v if U[i][a])
        right[a].extend((k, q * U[i][b]) for k, q in v if U[i][b])
        if i < 4:
            for j in G:
                add(H, v, e[4 + j, a, b], -16 * den * R * t * CROSS[i][j], True)
    for v in left + right:
        add(H, v, v, -den * (2 * R**2 - t * R - t**2))
    for (s, i, j, a, b), q in integer_table(data["charges"], 5, d, x):
        assert s in (0, 1) and 0 <= i < j < 8 and i // 4 == j // 4 and a in G and b in G
        for k in G:
            f = (lambda i, a: e[i, k, a]) if s else (lambda i, a: e[i, a, k])
            add(H, f(i, a), f(j, b), q * R**2, True)
    if mode == "M":
        return lift_mixed(H, e, doc, x), G0
    if mode == "D":
        assert not data["pairs"] and not data["joint"]
        return [H], G0
    # Row list W, separately in each of the four right address slots.
    maps = [
        ((0, 1), (1, 1), (2, 1), (3, 1)),
        ((2, 1), None, (0, 1), None),
        ((0, 1), (1, 1), (2, -1), (3, -1)),
    ]
    W = []
    for f in maps:
        for i, a in product(G, G):
            W.append(
                [
                    [(p, s * m) for p, s in e[i, a, b]] if item else []
                    for item in f
                    for b, m in [item or (0, 0)]
                ]
            )
    for l in range(64, 80, 4):
        W.append([[(l + b, 1)] for b in G])
    D = [[0] * 52 for _ in range(52)]
    for (i, j), q in integer_table(data["pairs"], 2, d, x):
        assert 0 <= i <= j < 52
        assert mode == "S" or not (48 <= i < 51 and j == 51)
        for r in G:
            add(H, W[i][r], W[j][r], -(R**2) * q, i != j)
        D[i][j] = D[j][i] = q * R**2
    B = [row[:-1] for row in D[:-1]] if mode == "P" else D
    L = list(range(48)) + ([51] if mode == "P" else [])
    T = [[D[i][j] for j in L] for i in L]
    for (i, j), q in integer_table(data["joint"], 2, d, x):
        assert 0 <= i < j < 12 and i % 4 != j % 4
        for h in G:
            T[4 * i + h][4 * j + h] += R**2 * q
            T[4 * j + h][4 * i + h] += R**2 * q
    return [H, B, T], G0


def kernels(mode, x):
    out = [[] for _ in range({"D": 1, "M": 5}.get(mode, 3))]
    if mode == "S":
        return out
    t = 308 + x
    for k, r, y in product(
        range(1 if mode == "D" else 2), range(2), range(2 if mode == "M" else 1)
    ):
        A = [[[0] * 4 for _ in G] for _ in range(6)]
        for i in [2 * k, 2 * k + 1, 4, 5]:
            for a, b in product(G, G):
                A[i][a][b] = (-R if k and i == 5 else R) * U[i][a] * U[i][b]
        d, b = (0, 3) if k else (2, 1)
        A[2 * k + r][d][d] += 2 * t
        A[4 + y][b][b] += (-2 if k and y else 2) * t
        # First nonzero entries in the two (unnormalized) columns equal 1.
        out[0].append(
            [
                A[i][u if u < 4 else 0][v if v < 4 else 0] if i < 6 else 0
                for i, u, v in layout(mode)
            ]
        )
        if mode == "D":
            continue
        if mode == "M":
            mixed_kernels(A, k, y, out)
            continue
        for b0, tests in enumerate([(4, 1, 3), (5, 1 if k else 3)]):
            items = layout(mode)[64:76:4] if b0 == 0 else [(5, 5, 0)]
            for y in tests:
                v = [0] * 4
                for u, s in entries(y):
                    v[u] = s
                col = []
                for m in [v, [v[2], 0, v[0], 0], [v[0], v[1], -v[2], -v[3]]]:
                    col.extend(sum(c * d for c, d in zip(row, m)) for X in A[:4] for row in X)
                for label, w, _ in items:
                    col.append(sum(c * d for c, d in zip(A[label][0 if w >= 4 else w], v)))
                if any(col):
                    out[b0 + 1].append(col)
    return out


def sample(mode, doc, x):
    # x = 4z,  R*t = 308+x. The factor below is common to all entries.
    forms, G0 = main_form(mode, doc, x)
    c = int(doc["denominator"]) * 4 ** doc["degree"]
    for j, (A, vs) in enumerate(zip(forms, kernels(mode, x), strict=True)):
        metric = [1] * len(A) if j else G0
        m = 100000 if j else doc["margin"]
        assert A == list(map(list, zip(*A)))
        for v in vs:
            assert len(v) == len(A)
            assert all(sum(a * b for a, b in zip(row, v)) == 0 for row in A)
        for v in vs:
            w = [(h, y * metric[h]) for h, y in enumerate(v) if y]
            add(A, w, w, c)
        for i, row in enumerate(A):
            for h in range(len(row)):
                row[h] *= m
            row[i] -= metric[i] * c * R**2
    return forms


def det(A):
    # Normalize by a common positive integer and take trailing minors.
    g = gcd(*(x for row in A for x in row))
    A = [[q // g for q in row] for row in A]
    prev = 1
    for j in reversed(range(len(A))):
        p = A[j][j]
        if p <= 0:
            raise ValueError(("nonpositive determinant", j, p))
        for i in range(j):
            u = A[j][i]
            for k in range(i + 1):
                q, r = divmod(p * A[i][k] - u * A[j][k], prev)
                if r:
                    raise ArithmeticError("nonintegral Bareiss step")
                A[i][k] = q
        prev = p
    return prev


def check(mode, doc):
    d = 2 if mode == "D" else 3
    assert doc["range"] == [-2, 1] and doc["variable"] == [200, 77]
    assert doc["degree"] == d and doc["margin"] == (16 if mode == "D" else 125)
    if mode in ("P", "S"):
        a, b = doc["sectors"]
        assert a["joint"] == b["joint"]
        assert {tuple(row) for row in a["charges"] if row[0]} == {
            tuple(row) for row in b["charges"] if row[0]
        }
    samples = {k: sample(mode, doc, k) for k in range(-8, 5, 6 // d)}
    print(mode, len(samples), "null vector evaluations", flush=True)
    for lo in [-8, -2]:
        nodes = [samples[lo + k * 6 // d] for k in range(d + 1)]
        for i, mats in enumerate(zip(*nodes, strict=True)):
            v = (
                [(1, 0, 0), (-1, 4, -1), (0, 0, 1)]
                if d == 2
                else [(1, 0, 0, 0), (-5, 18, -9, 2), (2, -9, 18, -5), (0, 0, 0, 1)]
            )
            bits = []
            for c in v:
                A = [
                    [sum(t * g for t, g in zip(entries, c)) for entries in zip(*rows)]
                    for rows in zip(*mats)
                ]
                bits.append(det(A).bit_length())
            print(
                mode,
                "start",
                lo,
                "matrix",
                i,
                "order",
                len(A),
                "positive determinant bit lengths",
                bits,
                flush=True,
            )


def main():
    if not __debug__:
        raise ValueError("Enable assertions")
    data = json.loads((HERE / "supports.json").read_bytes())
    check("M", json.loads((HERE / "overlap.json").read_bytes()))
    for mode in ("D", "P", "S"):
        check(mode, data["four" if mode == "D" else "binary"])
    print("Reverse fraction-free elimination passed.")


if __name__ == "__main__":
    main()
