"""Exact Hilbert--Schmidt checks on a compressed common-record transfer."""
from fractions import Fraction as F
from itertools import product


S = list(product((-1, 1), repeat=2))
I = range(len(S))


def matrix(f):
    return [[f(i, j) for j in I] for i in I]


def dot(a, b):
    return matrix(lambda i, j: sum(a[i][k]*b[k][j] for k in I))


def power(a, k):
    q = matrix(lambda i, j: int(i == j))
    for _ in range(k):
        q = dot(q, a)
    return q


def tr(a):
    return sum(a[i][i] for i in I)


def contraction(a, b):
    return sum(a[i][j]*b[j][i] for i in I for j in I)


def gram(q, w):
    return matrix(lambda i, j: q**sum(a != b for a, b in zip(S[i], S[j]))*w[i]*w[j])


P = matrix(lambda i, j: F(S[i][1] == S[j][1], 2))


def case(beta, ratio, strength):
    base = gram(beta, [1, 2, 1, 2])
    T = dot(P, dot(base, P))
    L = gram(ratio, [1, 3, strength, 3*strength])
    K = dot(P, dot(L, P))
    B = dot(T, dot(K, T))
    H = dot(T, T)
    for k in range(1, 5):
        assert tr(power(dot(H, dot(L, P)), k)) == tr(power(B, k))
    assert tr(power(B, 2)) > 0
    if ratio == 1:
        assert tr(B)**2 == tr(dot(B, B))
    else:
        assert tr(B)**2 > tr(dot(B, B))
    h2 = contraction(B, B)
    X = [matrix(lambda i, j: S[i][a]+S[j][a]) for a in (0, 1)]
    Bx = [dot(T, dot(matrix(lambda i, j: A[i][j]*L[i][j]), T)) for A in X]
    means = [contraction(d, B)/h2 for d in Bx]
    table = [[contraction(Bx[a], Bx[b])/h2-means[a]*means[b]
              for b in (0, 1)] for a in (0, 1)]
    assert table[0][0] >= 0 and table[1][1] >= 0
    assert table[0][1] == table[1][0]
    assert table[0][0]*table[1][1] >= table[0][1]**2
    norm = 0
    sums = [[0, 0], [0, 0]]
    for i, j, k, l in product(I, repeat=4):
        w = L[i][j]*H[j][k]*L[k][l]*H[l][i]
        norm += w
        for a, b in product(range(2), repeat=2):
            sums[a][b] += w*(X[a][i][j]-means[a])*(X[b][k][l]-means[b])
    assert norm == h2
    assert all(sums[a][b] == h2*table[a][b] for a, b in product(range(2), repeat=2))
    return tr(dot(L, L)) != tr(dot(K, K))


if __name__ == "__main__":
    passed = failed = 0
    for args in product((F(1, 2), F(2, 3), F(4, 5)),
                        (F(1, 3), F(2, 3), F(1)), (1, 2, 3)):
        failed += case(*args)
        passed += 1
    assert failed > 0
    print(passed, "joint compressed covariance tests,", failed, "unprojected discrepancies")
