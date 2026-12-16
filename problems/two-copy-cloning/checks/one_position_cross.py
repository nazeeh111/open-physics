#!/usr/bin/env python3
"""Alternative check of one-sided positivity using the table in matching.tex.

The input is a TeX source. Extract the 56 fixed variables per contact
from that source, assemble the cross coefficients from the unsimplified
shifted cell expression, and compute a rational residual estimate for
the solve. Test the strict matrix inequalities by integer minors in
reverse order. The null-direction argument is in the manuscript.
"""

from fractions import Fraction as F
from itertools import product
from pathlib import Path
import re
from runpy import run_path
import sys

if not __debug__:
    raise SystemExit("Verification requires enabled assertions.")

BASE = Path(__file__).resolve().parent
helpers = run_path(str(BASE / "matching_cross.py"))
Ball = helpers["Ball"]
invert = helpers["invert"]
dot = helpers["dot"]
G = range(4)
cells = list(product(G, repeat=2))
dots = range(16)
freq = ((1, 1, 1, 1), (1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1))
omitted = {6, 22, 32, 35, 44, 46}


def tokens(filename):
    text = Path(filename).read_text()
    lines = re.findall(r"^(-?\d+(?:&-?\d+){7})\\\\", text, re.M)
    assert len(lines) == 28
    table = {}
    for row in lines:
        v = list(map(int, row.split("&")))
        for k in (0, 4):
            table[v[k]] = v[k + 1 : k + 4]
    assert len(table) == 56 and set(table) <= set(range(104))
    return table


def orbit(f, point):
    # Generate by adjacent transpositions and by the local involution.
    todo = [(point, 1)]
    out = {}
    while todo:
        x, s = todo.pop()
        if x in out:
            if out[x] != s:
                return {}
            continue
        out[x] = s
        for p in ((0, 2, 1, 3), (0, 1, 3, 2)):
            todo.append((tuple(p[i] for i in x), s))
        if f == "N":
            todo.append((x[2:] + x[:2], s))
        elif f != "d":
            sign = -freq[x[0]][x[1]] if f == "E" else 1
            todo.append((x[:-2] + (x[-1], x[-2]), s * sign))
    return out


def mapping():
    used = {}
    free = 0
    for f, arity in zip("CLWdNE", [2, 4, 3, 2, 4, 4], strict=True):
        for x in product(G, repeat=arity):
            if (f, x) in used or (f == "d" and x[0] == 0):
                continue
            o = orbit(f, x)
            if not o:
                used[f, x] = (0, 0)
                continue
            for v, c in o.items():
                used[f, v] = free, c
            free += 1
    assert free == 104
    return used


slots = mapping()


def setup(index):
    # Each box contains the isolating intervals in Sect. 2.
    s, c, mu, _ = list(helpers["boxes"]())[index]
    t, p = 2 / s, 16 / (s * (s - 1))
    if index == 1:
        g = (5 + 3 * c) / 8
        M = (8 + 12 * c - 9 * c * c * c - 3 * c * c * c * c) / 16
        mu = (t * t * (1 - 3 * c * c * c * c / 4) - (1 - p * g) * (1 - p * g)) / (
            p * (g * (1 - p * g) - t * M)
        )
    x = 2 * c * c - 1
    a = t * (1 + 6 * x - 3 * (2 * x * x - 1)) / 8 + p * mu * (1 + 6 * c + 9 * x) / 32
    b = t * (12 * c - 12 * c * x) / 8 + p * mu * (6 + 18 * c) / 32
    length = 1 - p * (1 - mu / 2) * (5 + 3 * c) / 8
    # Divide each direction by the entry of its zeroth angle.
    data = []
    for sign in (1, -1):
        y = (sign * length - a) / b
        d = (Ball(1), c + y, x + 2 * c * y)
        mass = (1 + sign * a / length) / 2
        values = [d[(i > 0) + (j > 0)] for i, j in cells]
        vecs = []
        for i in (0, 1):
            vecs.append(
                [sum(freq[i][k] * values[4 * k + (k ^ n)] for k in G) / 4 for n in G]
                + [sign * z for z in values]
            )
        data.append((mass, vecs + [values]))
    W = [[(mass, v[i]) for mass, v in data] for i in (0, 1)]
    W.extend([[(mass, v[2])] for mass, v in data])
    return (t, p, mu), W


def prices(params, constants=None):
    def get(f, *pos):
        row, s = slots[f, pos]
        return s * params[row]

    if constants is None:
        t = p = mu = F(0)
        unit = 0
    else:
        t, p, mu = constants
        unit = 1
    q = p * (1 - mu / 2)
    r = [
        sum(get("C", i, i) for i in G) - unit + q / 4,
        sum(get("C", i, i ^ 1) + 4 * get("d", 1, i) for i in G) + q / 8,
    ]
    for n, (i, j) in enumerate(((0, 0), (0, 1), (1, 2))):
        if n:
            r.append(q / 32)
        for k, l in [(i, j)] if n else [(d, d) for d in G]:
            r[0 if not n else n + 1] += sum(get("W", a, k, l) for a in G) + sum(
                get("L", a, b, k, l) for a, b in cells
            )
    Q = [[[F(0) for j in range(n)] for i in range(n)] for n in [20, 20, 16, 16]]
    for b in (0, 1):
        for n, m in cells:
            Q[b][n][m] = get("C", n, m)
        for i, j, l in product(G, repeat=3):
            Q[b][4 + 4 * i + j][4 + 4 * i + l] = get("L", b, i, j, l)
            Q[b][i][4 + 4 * j + l] = get("E", b, i, j, l)
    for a, (i, j) in enumerate(cells):
        for u, (k, l) in enumerate(cells):
            M = F(0)
            if i == k:
                M = get("W", i, j, l)
            elif j == l:
                M = get("d", i ^ k, j)
            N = get("N", i, j, k, l)
            Q[2][a][u] = M + N
            Q[3][a][u] = M - N
            # Add N and the whole cell objective. The Fourier transform
            # of each entry contributes to just one row and one column.
            weight = N
            if i == k and j == l:
                weight += t * freq[i][j] / 8
            if i == k == 0:
                weight += p * mu / 64
            if j == l == 0:
                weight += p * mu / 64
            for b in (0, 1):
                Q[b][i ^ k][4 + 4 * j + l] -= freq[b][k] * weight / 2
    for b in (0, 1):
        for j in range(4, 20):
            for i in G:
                Q[b][j][i] = Q[b][i][j]
    return Q, r


def equations(W, z, cst=None):
    Q, r = prices(z, cst)
    # Traverse orbits using just the stabilizer of b.
    out = []
    for b, group in enumerate(W):
        if b == 1:
            reps = [0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15]
        elif not b:
            reps = [0, 1, 4, 5, 8, 9, 10]
        else:
            reps = [0, 1, 4, 5, 6]
        for _, v in group:
            out.extend(dot(Q[b][i], v) for i in reps)
    assert len(out) == 50
    return list(map(Ball.cast, r + [x for i, x in enumerate(out) if i not in omitted]))


def recover(b, A):
    R = range(len(A))
    # Round the linear map, bound inverse error by an infinity-norm test.
    D = 10**23
    C = [[F(round(w.m * D), D) for w in row] for row in A]
    inv = invert(C)
    approx = [-F(round(dot(row, [w.m for w in b]) * D), D) for row in inv]
    op = max(sum(map(abs, row)) for row in inv)
    noise = max(
        sum(abs(v.m - z) + v.r for v, z in zip(row, c, strict=True))
        for row, c in zip(A, C, strict=True)
    )
    assert op * noise < F(1, 10000)
    residual = max((dot(A[i], approx) + b[i]).upper() for i in R)
    rad = op * residual / (1 - op * noise)
    assert rad < F(1, 10**8)
    return [Ball(z, rad) for z in approx]


def minors(M):
    n = len(M)
    D = 10**14
    A = [[round(x.m * D) for x in r] for r in M]
    error = 1 + max(int(D * sum(x.r for x in row) + n) for row in M)
    assert error * 10**5 < D
    for i in range(n):
        A[i][i] -= error
    p = 1
    for j in reversed(range(n)):
        a = A[j][j]
        assert a > 0
        for r, s in product(range(j), repeat=2):
            A[r][s], rem = divmod(a * A[r][s] - A[r][j] * A[j][s], p)
            assert rem == 0
        p = a
    return error


def check(table, index):
    cst, W = setup(index)
    par = [F(table[i][index], 10**7) if i in table else F(0) for i in range(104)]
    free = [i for i in range(104) if i not in table]
    A = []
    for i in free:
        v = [F(0)] * 104
        v[i] = F(1)
        A.append(equations(W, v))
    x = recover(equations(W, par, cst), list(zip(*A)))
    for i, y in zip(free, x, strict=True):
        par[i] = y
    Q, r = prices(par, cst)
    for t in r:
        assert abs(t.m) <= t.r
    charges = []
    for M, vs in zip(Q, W, strict=True):
        for row in M:
            for _, v in vs:
                e = dot(row, v)
                assert abs(e.m) <= e.r
        M = [
            [
                Ball.cast(x)
                + sum(m * v[i] * v[j] for m, v in vs) / 16
                - F(int(i == j), 10**5)
                for j, x in enumerate(row)
            ]
            for i, row in enumerate(M)
        ]
        charges.append(minors(M))
    print(
        "case",
        index,
        "72 positive trailing minors, charges in 10^-14 units",
        charges,
        flush=True,
    )


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else BASE.parent / "paper/matching.tex"
    table = tokens(path)
    for k in range(3):
        check(table, k)
