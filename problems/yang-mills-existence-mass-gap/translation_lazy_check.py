"""Scaled-integer lazy overlap and equivariant path composition tests."""
from math import comb


def matrix(H, j):
    # K(a,b,r), r = y label minus x label. Each high pair protects its neighbor.
    return [[[1 + (9+2*a+b+j)*(((r+j+a+2*b) % H) < 2)
              for r in range(H)] for b in range(2)] for a in range(2)]


def binary(U, V, op):
    return [[[op(u, v) for u, v in zip(p, q)] for p, q in zip(A, B)] for A, B in zip(U, V)]


def plus(U, V):
    return binary(U, V, int.__add__)


def scale(U, a):
    return [[[a * u for u in p] for p in A] for A in U]


def rotate(U, k=1):
    return [[p[k:] + p[:k] for p in A] for A in U]


def compose(U, V):
    H = len(U[0][0])
    return [[[sum(U[a][b][r] * V[b][c][(s-r) % H]
                  for r in range(H) for b in range(2))
              for s in range(H)] for c in range(2)] for a in range(2)]


def check(H, n):
    # Use unnormalized I+R and multiply every original kernel by two.
    Id = [[[int((a == b) and (s == 0)) for s in range(H)] for b in range(2)] for a in range(2)]
    D, C, low, zeros = Id, [Id], Id, scale(Id, 0)
    changed_order, entries = 0, 0
    for j in range(n):
        K = matrix(H, j)
        U = binary(K, rotate(K, -1), min)
        PU = plus(U, rotate(U))
        V = binary(scale(K, 2), PU, int.__sub__)
        for a in range(2):
            for b in range(2):
                for r in range(H):
                    assert K[a][b][r] <= 2 * PU[a][b][r] <= 4 * K[a][b][r]
                    entries += 1
        assert compose(rotate(D), K) == compose(D, rotate(K)) == rotate(compose(D, K))
        changed_order += compose(D, K) != compose(K, D)
        D = compose(D, scale(K, 2))
        low = compose(low, plus(scale(V, 2), PU))
        C = [plus(compose(A, V), compose(B, U)) for A, B in zip(C + [zeros], [zeros] + C)]
    rebuilt = half = zeros
    for j, A in enumerate(C):
        for _ in range(j):
            A = plus(A, rotate(A))
        rebuilt = plus(rebuilt, A)
        half = plus(half, scale(A, 2**(n-j)))
    assert rebuilt == D and half == low
    for a in range(2):
        for b in range(2):
            for r in range(H):
                assert 4**n*low[a][b][r] <= 7**n*D[a][b][r]
    return entries, changed_order


def lazy_mix(H):
    n = 4*H**2
    hist = [0] * H
    for i in range(n+1):
        hist[i % H] += comb(n, i)
    total = 2**n
    assert all(10000*abs(H*v-total) <= total for v in hist)
    return len(hist)


if __name__ == "__main__":
    parts = [check(H, n) for H in range(3, 11) for n in (1, 3, 5, 9, 16)]
    print("minorization entries, noncommuting steps:", *(sum(t) for t in zip(*parts)))
    print("binomial residue masses:", sum(lazy_mix(H) for H in range(3, 16)))
