"""Exact local example with two exceptional rays and a joint field of degree eight."""
from fractions import Fraction as Q
from itertools import combinations, product
from quartic import norm, add, diff, mul, dot, cross, remainder, as_vector

if not __debug__:
    raise SystemExit("Enable assertions.")

# Low degree first.
P = (147, -203, 256, -219, 172, -121, 48, -25, 9)
one = (1,)
t = (0, 1)
zero = ()


def prove_degree():
    def value(x):
        return sum(a*x**j for j, a in enumerate(P))
    assert value(Q(14, 10))*value(Q(15, 10)) < 0
    # Any proper factorisation of this degree-eight polynomial modulo
    # eleven would yield a monic divisor of degree at most four.
    assert P[-1] % 11
    checked = 0
    for k in range(1, 5):
        for v in product(range(11), repeat=k):
            assert remainder(P, v+(1,), 11)
            checked += 1
    print("Sign change on (7/5,3/2), no monic divisor among", checked, "modulo 11.")


def red(v):
    # Work over Q with a monic divisor for exact zero testing.
    return remainder(v, tuple(Q(x, 9) for x in P))


def rank(v):
    # Rank equals the dimension of the rational span of the coordinates.
    rows = [[Q(0) for j in range(8)] for x in v]
    for row, x in zip(rows, v):
        a = red(x)
        row[:len(a)] = map(Q, a)
    k = 0
    for j in range(8):
        i = next((i for i in range(k, 3) if rows[i][j]), None)
        if i is None:
            continue
        rows[k], rows[i] = rows[i], rows[k]
        for i in range(k+1, 3):
            q = rows[i][j]/rows[k][j]
            rows[i] = [y-q*z for y, z in zip(rows[i], rows[k])]
        k += 1
    return k


def verify():
    X = (t, (-1,), add(one, mul(t, t)))
    L = (one, t, zero)
    R = ((0, -1), one, one)
    assert cross(L, R) == X
    H, K, J = map(as_vector, [(1, -1, -2), (2, -2, 1), (1, 1, 1)])
    u = cross(H, X)
    v = cross(K, u)
    w = cross(J, v)
    # A dot product with (1+s^2,s,-1) has these coefficients.
    def equation(r):
        return (r[0], r[1], diff(r[0], r[2]))
    C, B, A = cross(equation(X), equation(w))
    assert A == (-7, 9, 1, 5) and B == (7, -2, 8, 0, 3)
    assert C == (14, -7, 13, -1, 5)
    assert diff(mul(B, B), mul(A, C)) == P and red(A)
    Y = (add(A, C), B, diff(zero, A))
    M, N = (zero, A, B), (A, diff(zero, B), A)
    assert all(not red(z) for z in cross(cross(M, N), Y))
    V = [X, L, R, Y, M, N, u, v, w]
    ranks = [rank(r) for r in V]
    assert ranks == [3, 2, 2, 3, 2, 2, 2, 2, 2], ranks
    E = set()
    for i, j in combinations(range(9), 2):
        assert any(red(z) for z in cross(V[i], V[j]))
        if not red(dot(V[i], V[j])):
            E.add((i, j))
    assert E == {(0, 1), (0, 2), (1, 2), (0, 3), (3, 4), (3, 5), (4, 5),
                 (0, 6), (6, 7), (7, 8), (3, 8)}
    print("Nine distinct rays, eleven edges, two exceptional coordinate triples.")
    print("The direct edge and a path of length four give independent equations.")


if __name__ == "__main__":
    prove_degree()
    verify()
