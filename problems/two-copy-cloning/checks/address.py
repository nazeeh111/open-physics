"""Rational checks of the address calculation for two-copy cloning.

No solver or floating point library is needed.  The proof for all dimensions
is in the paper.  Tests below include compressed and direct address arrays.
"""

from fractions import Fraction as Q
from itertools import product
from math import comb
from random import Random

G = range(4)
QUARTIC = (24, -12, -20, -1, 1)
BOUNDARY = (192, 448, -16, -464, -224, 8, 13)


def evaluate(p, x):
    y = 0
    for v in reversed(p):
        y = y * x + v
    return y


def shift(p, h):
    return tuple(
        sum(p[j] * comb(j, i) * h ** (j - i) for j in range(i, len(p))) for i in range(len(p))
    )


def bracket(p, lo, hi):
    a, b = Q(lo), Q(hi)
    assert evaluate(p, a) < 0 < evaluate(p, b)
    return a, b


def params(s):
    r = s * (s**2 - 4) / (4 * s**2 + 4 * s - 6)
    alpha = 2 - 6 / (s * (s + 1))
    beta = 2 / s
    w = (s - 2) * (s + 2) ** 2 / (2 * s * (s + 1))
    return r, alpha, beta, w


def certificates(s):
    """Check the null direction and remaining scalar coefficients."""
    r, alpha, beta, w = params(s)
    u = (alpha - beta) / 4
    d = u + beta
    assert s * u == r * (alpha / 2 + 1)
    assert s == 2 * d + 2 * s * u
    assert w == (s + 2) * u
    assert s * (s + 1) * (s - 1 - 4 * r) == 3 * (s - 2 * r)
    assert (s - 1) * r - 4 == evaluate(QUARTIC, s) / (4 * s * (s + 1) - 6)
    delta = 2 * r / s
    v = (1 - delta) / (1 - 3 * delta / 4)
    K = r * (1 + 2 / s) ** 2 / (1 - delta * (3 + 1 / (1 + v)) / 4)
    L = s - w - 8 / s
    assert L == (s**3 - 12 * s - 8) / (2 * s * (s + 1))
    assert L + 3 * (w - K) == evaluate(BOUNDARY, s) / (4 * s * s * (s + 1) ** 2 * (5 * s + 8))
    if s >= 5:
        assert L > 0 and L + 3 * (w - K) > 0
    # Independent direct comparison on the three constant off-diagonal
    # coordinates. The zero coordinate of Z has been removed.
    X = [d, u, u, u]
    Z = [1, 0, 0, 0]

    def score(x, y, z):
        assert x[0] == y[0]
        return (
            s * (dot(x, x) + dot(y, y)) / 2
            + (s - w) * dot(z, z)
            + w * sum(z) ** 2
            - 4 * dot(x, z)
            - r * ((sum(x) / 2 + sum(z)) ** 2 + (sum(y) / 2 + z[0]) ** 2)
        )

    assert score(X, X, Z) == 0
    for k in range(11):
        v = [Q(i == k) for i in range(11)]
        a, b, c = v[:4], [v[0]] + v[4:7], v[7:]
        assert score(plus(X, a), plus(X, b), plus(Z, c)) == score(a, b, c)


def dot(x, y):
    return sum(u * v for u, v in zip(x, y, strict=True))


def plus(x, y):
    return [u + v for u, v in zip(x, y, strict=True)]


def chi(i, j):
    return 1 if i == j or i * j == 0 else -1


def check_arrays(m, n, seed):
    """Use rational Householder transformations of both private spaces."""
    rng = Random(seed)

    def orth(q):
        v = [rng.choice([-5, -2, 1, 3]) for _ in range(q)]
        return [
            [int(i == j) - Q(2 * v[i] * v[j], dot(v, v)) for j in range(q)] for i in range(q)
        ]

    U, V, W = (orth(q) for q in (4 * m, 4 * n, 4 * n))
    I, J = range(m), range(n)
    xy = {}
    ix = [(k, r, l, v) for k, r, l, v in product(G, I, G, J)]
    P, Q0 = list(range(4 * m)), list(range(4 * n))
    rng.shuffle(P)
    rng.shuffle(Q0)
    for k, r, l, v in ix:
        xy[k, r, l, v] = (
            [
                sum(
                    U[P[a]][k * m + r] * V[Q0[a]][l * n + v] * (a + 1)
                    for a in range(i, 4 * min(m, n), 4)
                )
                for i in G
            ],
            [W[j][l * n + v] * (r + 2 * j + 1) if j == k else 0 for j in G],
        )
    A, B, Z = {}, {}, {}
    nx = ny = rxy = 0
    for p, (x, y) in xy.items():
        k, _, l, _ = p
        A[p] = sum(chi(i, k) * x[i] for i in G)
        B[p] = sum(chi(i, l) * x[i] for i in G)
        Z[p] = sum(y)
        if k == l:
            assert A[p] == B[p]
        nx += dot(x, x)
        ny += dot(y, y)
        rxy += sum(chi(i, j) * x[i] * y[j] for i, j in product(G, G))
    assert sum(u * u for u in A.values()) == sum(u * u for u in B.values()) == nx
    assert sum(u * u for u in Z.values()) == ny
    assert sum(A[p] * Z[p] for p in ix) == rxy
    left = right = 0
    for r, v, j in product(I, J, G):
        la = rb = 0
        for k in G:
            x, y = xy[k, r, j, v]
            la += sum(Q(chi(i, k), 2) * x[i] for i in G) + y[k]
            x, y = xy[j, r, k, v]
            rb += sum(Q(chi(i, k), 2) * x[i] for i in G) + y[k]
        assert la == sum(A[k, r, j, v] / 2 + Z[k, r, j, v] for k in G)
        assert rb == sum(B[j, r, k, v] for k in G) / 2 + Z[j, r, j, v]
        left += la * la
        right += rb * rb
    assert sum(sum(Z[k, r, j, v] for k in G) ** 2 for r, v, j in product(I, J, G)) == ny
    assert left != right
    return nx, ny, rxy


def main():
    if not __debug__:
        raise ValueError("Enable assertions")
    assert shift(QUARTIC, -4) == (72, -156, 88, -17, 1)
    assert all(v > 0 for v in shift(QUARTIC, 5)[1:])
    assert all(v > 0 for v in shift(BOUNDARY, 4)[1:])
    assert all(v > 0 for v in shift((-8, -12, 0, 1), 4))
    a, b = bracket(QUARTIC, "5.15560291364301", "5.15560291364302")
    assert Q("0.57222518210") < (4 + a) / 16 < (4 + b) / 16 < Q("0.57222518211")
    c, e = bracket(BOUNDARY, "4.65925865619068", "4.65925865619069")
    assert 4 < c < e < 5 < a < b < 6
    for s in [a, b, c, e] + [Q(i, 5) for i in range(11, 151)]:
        certificates(s)
    for m, n in [(1, 2), (3, 1), (2, 3), (4, 4)]:
        check_arrays(m, n, 369 + m + 10 * n)
    print("Checked both polynomials, 144 parameter tests and four rational arrays.")
    print("Uniform score strictly between 0.57222518210 and 0.57222518211.")


if __name__ == "__main__":
    main()
