"""Second proof by Cartesian expansions and explicit integer factors."""

from fractions import Fraction as Q
from math import isqrt

from alternate import DEC, SCALE, Grid, ensure, projection, table
from envelope import components, rows

FIXED = 10**38
GRID = 10**25


def factor(M, name):
    # Produce L with a strictly diagonally dominant positive residual M − L L^t.
    n = len(M)
    ensure(
        all(len(a) == n for a in M)
        and all(a[j] == M[j][i] for i, a in enumerate(M) for j in range(i)),
        ("square", name),
    )
    D = [[v * 10**48 for v in r] for r in M]
    need = 8 * n * (1 + isqrt(max(max(abs(v) for v in a) for a in D)))
    for k in range(n):
        v = D[k][k] - need
        ensure(v > 0, ("pivot", name, k))
        x = isqrt(v)
        D[k][k] -= x * x
        y = [D[j][k] // x for j in range(k + 1, n)]
        for i, u in enumerate(y, k + 1):
            D[i][k] -= u * x
            for j in range(k + 1, i + 1):
                D[i][j] -= u * y[j - k - 1]
    for j in range(n):
        ensure(
            D[j][j] > sum(abs(D[max(i, j)][min(i, j)]) for i in range(n) if i != j),
            ("residual", name, j),
        )


def form(C, A):
    # Add the blocks directly in the coordinates (Gram dual, origin value).
    m = len(A[0])
    out = [[0] * m for i in range(m)]
    for row, x in zip(C, A, strict=True):
        z = [0] * m
        for a, b in zip(row, A, strict=True):
            if a:
                for j, c in enumerate(b):
                    z[j] += a * c
        for i, b in enumerate(x):
            if b:
                for j in range(m):
                    out[i][j] += b * z[j]
    return out


def second(data):
    g = Grid(data)
    n = g.n
    ensure(
        data["tax"] > 0 and min(data["edge"], data["whole"], *data["gamma"]) >= 0,
        "prices",
    )
    G, V = projection(data, g)
    # Verify all angular row prices with a separate method of integration.
    rows(data, g)
    A, _ = table()
    for T in G:
        factor(T, "weight")
    tested = 0
    for m, signs, budget in components(data, g):
        for index, U in enumerate(signs):
            zero = index == 0 and m == 0
            order = n - 1 + (12 if m < 12 else 0)
            T = [a[:order] for a in G[m % 2][:order]]
            X = [[0] * order + [SCALE]] + [a + [0] for a in T[: n - 1]]
            if zero:
                R = [[Q(a, DEC) for a in r] for r in data["mean"]]
                top = [
                    [v - w for v, w in zip(row, c, strict=True)]
                    for row, c in zip(R, U, strict=True)
                ]
            else:
                R = [
                    [
                        v + Q(int(j == k) * data["gamma"][j], DEC)
                        for k, v in enumerate(a)
                    ]
                    for j, a in enumerate(U)
                ]
            for i, a in enumerate(R):
                for j in range(n):
                    a[j] += Q(data["whole"] + int(i == j == 0) * data["edge"], 2 * DEC)
                    if m + 2 * index == 5:
                        ensure(data["lagrange"] >= 0, "multiplier")
                        a[j] += g.r[i] * g.r[j] * Q(data["lagrange"], DEC)
                    if m == 1 and not index:
                        a[j] += 10**11 * g.r[i] * g.r[j]
            B = [
                [
                    (GRID * v // 1 - 3 * n * int(i == j)) * (FIXED // GRID)
                    for j, v in enumerate(a)
                ]
                for i, a in enumerate(R)
            ]
            H = form(B, X)
            for i, a in enumerate(T):
                for j, k in enumerate(a):
                    H[i][j] += SCALE * FIXED * k
            if m < 12:
                Y = []
                for a, c in zip(T[n - 1 :], V[m % 2], strict=True):
                    b = c * SCALE
                    ensure(b == int(b), "endpoint scale")
                    Y.append(a + [int(b)])
                A1 = [[v * FIXED for v in a] for a in A[m]]
                ensure(all(v == int(v) for a in A1 for v in a), "kernel scale")
                C = [[int(z) for z in a] for a in A1]
                Z = [
                    [x + y for x, y in zip(a, b, strict=True)]
                    for a, b in zip(Y[:6], Y[6:], strict=True)
                ]
                W = form(C, Z)
                E = form(C, Y[6:])
                for i, row in enumerate(H):
                    for j in range(len(row)):
                        row[j] -= (1 - 2 * index) * (W[i][j] - E[i][j])
            factor(H, (m, index))
            tested += 1
    # Keep exact angle zero for the scalar polynomial in the pole moment.
    pay = [
        Q(x, DEC) - Q(y, z)
        for x, y, z in zip(data["price"], budget, data["weights"], strict=True)
    ]
    return pay, top, tested


def segment(s0, s1, A, B, tree):
    ensure(0 <= s0 < s1 <= 1, "interval")
    ensure(len(tree) == 3, "coefficient count")

    def coeff(y, x, h):
        # Equivalent quadratic in unnormalized hemisphere moments
        z, px, M, law = x
        n = len(z)
        diag = [Q(a, DEC) for a in law["gamma"]]
        slope = [
            p - d * Q(w, DEC) for p, d, w in zip(px, diag, law["weights"], strict=True)
        ]
        mu = Q(law["lagrange"], DEC)
        a = Q(law["center"], DEC)
        delta = Q(law["excess"], DEC)
        ensure(mu >= 0 and delta > 0 and a > 0, "tangent")
        p = mu * (delta * (2 * a - h) - a * a) / (a * a)
        for i in range(n):
            for j in range(n):
                y[i][j] += (
                    2 * p * z[i] * z[j]
                    + h * (diag[i] * (i == j) - M[i][j])
                    + z[i] * slope[j]
                    + z[j] * slope[i]
                )

    n = len(A[0])
    for i, y in enumerate(tree):
        H = [[0] * n for _ in range(n)]
        if i == 0:
            coeff(H, A, s0)
        if i == 1:
            coeff(H, A, s1)
            coeff(H, B, s0)
            H = [[u / 2 for u in row] for row in H]
        if i == 2:
            coeff(H, B, s1)
        ensure(
            len(y) == n
            and all(len(row) == n and all(v >= 0 for v in row) for row in y),
            "positive part",
        )
        matrix = [
            [(v * DEC // 1) - y[j][k] - n * int(j == k) for k, v in enumerate(row)]
            for j, row in enumerate(H)
        ]
        factor(matrix, ("interpolation", i))
    return 1
