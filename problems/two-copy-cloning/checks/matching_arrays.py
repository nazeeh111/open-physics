"""Integer tests of the four-setting identities and the attaining three-block array."""

from itertools import product
from random import Random
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("Use without -O.")
rng = Random(837491)
G = range(4)


def h(i, j):
    return 1 if not i or not j or i == j else -1


def tr(A):
    return list(zip(*A, strict=True))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def ip(A, B):
    return sum(dot(a, b) for a, b in zip(A, B, strict=True))


def mm(A, B):
    return [[dot(a, b) for b in tr(B)] for a in A]


def total(A):
    return [[sum(a) for a in zip(*r, strict=True)] for r in zip(*A, strict=True)]


def gate(n):
    # n times an orthogonal matrix.
    x, y = [[rng.choice((1, -1)) for _ in range(n)] for _ in range(2)]
    A = [[(n * (i == j) - 2 * x[i] * x[j]) * y[j] for j in range(n)] for i in range(n)]
    assert mm(A, tr(A)) == [[n * n * (i == j) for j in range(n)] for i in range(n)]
    return A


def signed(U, sign, V):
    return mm(tr(U), [[s * z for z in v] for s, v in zip(sign, V, strict=True)])


def arrays(n, m, k, l):
    U, V = [gate(n) for _ in G], [gate(m) for _ in G]
    Y = [[rng.randrange(-4, 6) for _ in range(m)] for _ in range(n)]
    a, b = [(-1) ** i for i in range(n)], [(-1) ** (j // 2) for j in range(m)]
    c = [h(l, k) * s for s in b]
    Z = {(i, j): mm(mm(U[i], Y), tr(V[j])) for i, j in product(G, repeat=2)}
    K = sum(
        h(i, j) * h(i, k) * h(l, j) * a[r] * b[s] * Z[i, j][r][s] ** 2
        for i, j in Z
        for r, s in product(range(n), range(m))
    )
    R = {(i, j): mm(signed(U[i], a, U[j]), Y) for i, j in Z}
    S = {(i, j): mm(Y, tr(signed(V[i], c, V[j]))) for i, j in Z}
    for W, q in [(R, n), (S, m)]:
        for i, j, u in product(G, repeat=3):
            assert ip(W[i, j], W[i, u]) == ip(W[0, j], W[0, u])
            assert ip(W[i, j], W[i, j]) == q**4 * ip(Y, Y)
    one_flip = 0
    for i, j, u, v in product(G, repeat=4):
        assert ip(R[i, j], S[u, v]) == ip(R[j, i], S[v, u])
        one_flip += ip(R[i, j], S[u, v]) != ip(R[j, i], S[u, v])
    assert K == sum(h(i ^ l, j ^ k) * ip(R[i, i], S[j, j]) for i, j in Z)
    T = total([Z[i, k] for i in G])
    H = total([Z[l, j] for j in G])
    good = sum(
        T[r][s] ** 2 + H[r][s] ** 2 for r, s in product(range(n), range(m)) if a[r] == c[s]
    )
    assert (
        ip(T, T) * n * n
        == ip(total([R[l, i] for i in G]), total([R[l, i] for i in G])) * m * m
    )
    assert 2 * good == ip(T, T) + ip(H, H) + ip(total(R.values()), S[k, k]) + ip(
        R[l, l], total(S.values())
    )
    return one_flip


def symmetry():
    for a, b, i, j, k, l in product(G, repeat=6):
        sign = h(a, k) * h(l, b) * h(a, b)
        assert sign * h(l ^ a, k ^ b) == h(l, k)
        assert sign * h(i ^ a, j ^ b) * h(i ^ a, k ^ b) * h(l ^ a, j ^ b) == h(i, j) * h(
            i, k
        ) * h(l, j)


def sharp():
    # sqrt(2) times the four isometries, with the three columns in order.
    u, v = (1, 1, 0, 0), (0, 0, 1, 1)
    W = [tr([u, v, w]) for w in [(0, 0, 1, -1), (0, 0, -1, 1), (1, -1, 0, 0), (-1, 1, 0, 0)]]
    sign = (1, 1, 1, -1)
    A = [signed(W[i], [sign[k] * h(i, k) for k in G], W[i]) for i in G]
    assert A[:2] == [[[2, 0, 0], [0, 0, 2], [0, 2, 0]]] * 2
    assert A[2] == [[0, 0, 2], [0, 2, 0], [2, 0, 0]]
    assert total(A[2:]) == [[0] * 3] * 3
    for num in range(1, 9):
        t = F(num, 20)
        X = [[1, 0, 0], [0, 1, 0], [0, 0, t]]
        Z = {(i, j): mm(mm(W[i], X), tr(W[j])) for i, j in product(G, repeat=2)}
        K = (
            sum(
                h(i, j) * h(i, k) * h(l, j) * sign[k] * sign[l] * Z[i, j][k][l] ** 2
                for i, j, k, l in product(G, repeat=4)
            )
            / 32
        )
        assert K == 1 + 2 * t
        g = 0
        for k, l in Z:
            x = sum(Z[i, k][k][l] for i in G)
            y = sum(Z[l, j][k][l] for j in G)
            assert x == y and (x == 0 or h(l, k) * sign[k] * sign[l] == 1)
            g += F(x * x, 64)
        assert g == 2
        assert t * K + (2 - t - t * t) * g / 2 == ip(X, X)


def scale(p, M):
    return [[p * z for z in row] for row in M]


def unilateral(n, m):
    """Only Alice has fixed position. Bob has all eight labels."""
    assert m >= 8
    U, V = [gate(n) for _ in G], [gate(m) for _ in G]
    X = [[rng.randint(-4, 7) for _ in range(m)] for _ in range(n)]
    sign = [(-1) ** i for i in range(n)]
    ell = [i % 4 for i in range(m)]
    out = [(-1) ** (i // 4) for i in range(m)]
    R = {(i, j): mm(signed(U[i], sign, U[j]), X) for i, j in product(G, repeat=2)}

    def sb(b, j, l):
        z = [a * h(d, b) for d, a in zip(ell, out, strict=True)]
        return tr(mm(signed(V[j], z, V[l]), tr(X)))

    S = {(b, j, l): sb(b, j, l) for b, j, l in product(G, repeat=3)}
    r = {
        (b, k): total([scale(h(i, b), R[i, i ^ k]) for i in G])
        for b, k in product(G, repeat=2)
    }
    # Relative to unit-norm gates, the lists R,r,S,Z use scales
    # n^2, 4n^2, m^2, nm respectively. The input stays unnormalized.
    for i, j in R:
        assert sum(ip(r[b, i], r[b, j]) for b in G) == 4 * sum(
            ip(R[a, a ^ i], R[a, a ^ j]) for a in G
        )
        for b in G:
            assert all(
                ip(r[b, u], S[b, i, j]) == h(b, u) * ip(r[b, u], S[b, j, i]) for u in G
            )
    raw = {(i, j): mm(mm(U[i], X), tr(V[j])) for i, j in R}
    Z = {
        (i, j): [[raw[i ^ d, j][v][w] for w, d in enumerate(ell)] for v in range(n)]
        for i, j in R
    }

    def signed_pair(L, T):
        return sum(sign[a] * out[b] * L[a][b] * T[a][b] for a in range(n) for b in range(m))

    failed = 0
    for i, j, k, l in product(G, repeat=4):
        z = 4 * signed_pair(Z[i, j], Z[k, l])
        assert z == sum(h(b, k) * ip(r[b, i ^ k], S[b, j, l]) for b in G)
        failed += z != sum(h(b, i) * ip(r[b, i ^ k], S[b, j, l]) for b in G)
        assert ip(Z[i, j], Z[i, l]) == ip(raw[0, j], raw[0, l])
        assert sum(ip(Z[a, j], Z[a ^ k, j]) for a in G) == sum(
            ip(raw[a, 0], raw[a ^ k, 0]) for a in G
        )
    # Check K and both selected averages independently.
    direct = sum(
        h(i, j) * sign[a] * out[b] * h(ell[b], j) * raw[i, j][a][b] ** 2
        for i, j in R
        for a in range(n)
        for b in range(m)
    )
    assert direct == sum(ip(r[b, 0], S[b, b, b]) for b in G)
    F = total([Z[i, 0] for i in G])
    J = total([Z[0, j] for j in G])
    assert signed_pair(F, F) == sum(ip(r[0, k], S[0, 0, 0]) for k in G)
    assert 4 * signed_pair(J, J) == sum(
        ip(r[b, 0], S[b, i, j]) for b, i, j in product(G, repeat=3)
    )
    return failed


if __name__ == "__main__":
    count = sum(
        arrays(n, m, k, l)
        for n, m in [(3, 5), (4, 3), (2, 6)]
        for k, l in product(G, repeat=2)
    )
    assert count > 0
    print("48 unequal-dimensional arrays. One-sided transpose fails at", count, "entries.")
    bad = sum(unilateral(n, m) for n, m in [(3, 8), (4, 9), (7, 10), (5, 8)])
    assert bad > 0
    print("Four one-sided arrays. Using the other shift fails at", bad, "entries.")
    symmetry()
    print("4,096 translations of the setting and position indices verified.")
    sharp()
    print("Three-block equality and matched support verified at eight rational parameters.")
