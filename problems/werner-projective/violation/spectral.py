"""Integer Schur tests for a stationary response and its angular averages."""

from fractions import Fraction as F
from functools import lru_cache

from geometry import S, channels, integer, require
from moments import A, D, ceil, floor, trigs

L = 10**26


def transpose(M):
    return list(zip(*M, strict=True))


def product(M, N):
    z = transpose(N)
    return [[sum(x * y for x, y in zip(a, b, strict=True)) for b in z] for a in M]


def quadratic(V, M):
    return product(transpose(V), product(M, V))


def positive(M, kind):
    # Lower bounds after each Schur elimination by rounding toward the
    # negative side, then charging one unit per remaining column.
    H = [list(r) for r in M]
    n = len(H)
    require(
        all(len(a) == n for a in H)
        and all(H[i][j] == H[j][i] for i in range(n) for j in range(i)),
        ("symmetry", kind),
    )
    margin = None
    for k in range(n - 1, -1, -1):
        p = H[k][k]
        require(p > 0, ("pivot", kind, k, p))
        margin = p if margin is None else min(margin, p)
        for i in range(k):
            x = H[k][i]
            for j in range(i + 1):
                H[i][j] += (-x * H[k][j]) // p
            H[i][i] -= k
    return margin


def prices(law):
    n = len(law["price"])
    P = law["period"]
    h = P // 2 + 1
    Y = [[list(w) for side in row for w in side] for row in law["rows"]]
    T = [0] * n
    for i, j, k, a, b, p, q, e in law["triangles"]:
        require(
            0 <= i < n
            and 0 <= j < n
            and 0 <= k < n
            and a in (0, 1)
            and b in (0, 1)
            and 0 <= p < P
            and 0 <= q < P
            and e > 0,
            "triangle",
        )
        Y[i][a * h + min(p, P - p)][j] += e
        Y[i][b * h + min(q, P - q)][k] += e
        d = abs(p - q)
        Y[j][(a ^ b) * h + min(d, P - d)][k] -= e
        T[i] += e
    return Y, T


def operators(law, Y):
    P = law["period"]
    n = len(Y)
    h = P // 2 + 1
    w = law["weights"]
    cos, powers = trigs(P)
    for m in range(P):
        for b in (0, 1):
            c = [cos[(m * k) % P] for k in range(h)]
            ph = c + [(-1) ** b * t for t in c]
            out = [
                [sum(u * row[k][j] for k, u in enumerate(ph)) for j in range(n)]
                for row in Y
            ]
            z = []
            for i in range(n):
                r = []
                for j in range(n):
                    # normalized variables x_i = integral b_i eta, no mass denominator left in x_i
                    size = S * sum(abs(t[j]) for t in Y[i])
                    require(size * 10**11 * L < w[i] * w[j] * A, "angular uncertainty")
                    frac = F(
                        (out[i][j] + out[j][i]) * S * powers[m], 2 * A * A * w[i] * w[j]
                    )
                    r.append(frac)
                z.append(r)
            yield m, b, z


@lru_cache(None)
def kernel():
    V = channels()
    return [
        [
            [F(0) if i >= 6 and j >= 6 else z[i % 6][j % 6] for j in range(12)]
            for i in range(12)
        ]
        for z in V
    ]


def test(law, chart, grams, values, costs):
    n = chart.n
    p = law["period"]
    require(p >= 24 and p <= 120 and p % 2 == 0, "period")
    w = law["weights"]
    require(len(w) == n and min(w) > 0, "mass")
    require(len(law["gamma"]) == n and min(law["gamma"]) >= 0, "diagonal reserve")
    rad = [
        [F(law["whole"] + int(i == j == 0) * law["edge"], 2 * S) for j in range(n)]
        for i in range(n)
    ]
    for q, G in enumerate(grams):
        positive(G, ("Gram", q))
    Y, T = prices(law)
    prices0 = None
    margins = []
    for m, b, Z in operators(law, Y):
        if m >= 12 and m > p // 2 and p - m >= 12:
            continue
        if m == 0 and b == 0:
            M = [[F(x, S) for x in row] for row in law["mean"]]
            prices0 = [[M[i][j] - Z[i][j] for j in range(n)] for i in range(n)]
        else:
            M = [
                [Z[i][j] + (F(law["gamma"][i], S) if j == i else 0) for j in range(n)]
                for i in range(n)
            ]
        if (m, b) in ((3, 1), (5, 0)):
            coeff = F(law["lagrange"], S)
            require(coeff >= 0, "nonnegative multiplier")
            for i, r in enumerate(chart.r):
                for j, wj in enumerate(chart.r):
                    M[i][j] += coeff * r * wj
        # Allow angular rounding and cosine/sinc errors by a diagonal correction.
        C = [
            [floor((M[i][j] + rad[i][j]) * L) - 2 * n * int(i == j) for j in range(n)]
            for i in range(n)
        ]
        q = m % 2
        G = grams[q]
        s = len(G) if m < 12 else n - 1
        G = [row[:s] for row in G[:s]]
        # Congruence by diag(1,G/D), then multiply the quadratic by L*D^2.
        X = [[D] + [0] * s] + [[0] + g for g in G[: n - 1]]
        W = quadratic(X, C)
        for i in range(s):
            for j in range(s):
                W[i + 1][j + 1] += L * D * G[i][j]
        if m < 12:
            Y0 = [a * D for a in values[q]]
            require(all(int(u) == u for u in Y0), "endpoint scale")
            Y1 = [[int(x)] + g for x, g in zip(Y0, G[n - 1 :], strict=True)]
            charge = kernel()[m]
            H = [
                [ceil((-1) ** b * u * L) + 12 * int(i == j) for j, u in enumerate(z)]
                for i, z in enumerate(charge)
            ]
            K = quadratic(Y1, H)
            for i in range(s + 1):
                for j in range(s + 1):
                    W[i][j] -= K[i][j]
        if m == 1 and b == 0:
            # The transverse component of the aligned first moment vanishes.
            h, k = integer(chart.r)
            y = product([h], X)[0]
            require(y[0] == k * D, "first radius")
            t = y[0]
            W = [
                [
                    W[i][j] * t * t
                    - t * (W[0][j] * y[i] + W[i][0] * y[j])
                    + W[0][0] * y[i] * y[j]
                    for j in range(1, s + 1)
                ]
                for i in range(1, s + 1)
            ]
        margins.append(positive(W, ("angular", m, b)))
    require(prices0 is not None, "mean")
    # The stored row budget is checked separately. It may be enlarged
    # to share exactly the same matrix with the independent proof.
    c = law["ceiling"]
    for a, b in zip(c, costs, strict=True):
        require(F(a, S) >= b, "row budget")
    costs = [F(a, S) for a in c]
    pay = [
        F(k, S) - (u + F(t, S)) * S / v
        for k, u, t, v in zip(law["price"], costs, T, w, strict=True)
    ]
    # In the mean channel an upper bound on the signed quadratic is needed.
    # One unit per entry covers the transcendental values.
    mean = [
        [F(ceil(x * L) + 2 * n * int(i == j), L) for j, x in enumerate(row)]
        for i, row in enumerate(prices0)
    ]
    return pay, mean, margins
