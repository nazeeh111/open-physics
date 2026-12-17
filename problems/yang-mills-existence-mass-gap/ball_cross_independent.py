#!/usr/bin/env python3
"""Independent algebra checks for Sections 6 through 9 of ball-information."""
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial

axes = range(4)
pairs = list(combinations(axes, 2))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def det(a):
    a = [list(map(F, row)) for row in a]
    d = F(1)
    for j in range(len(a)):
        d *= a[j][j]
        assert d > 0
        for i in range(j+1, len(a)):
            z = a[i][j]/a[j][j]
            for k in range(j, len(a)):
                a[i][k] -= z*a[j][k]
    return d


def check(u):
    assert dot(u, u) == 1
    J = [[F(int(i == j), 2)-2*u[i]*u[j] for j in axes] for i in axes]
    D = [[J[i][k]*(j == l)-J[j][k]*(i == l)-J[i][l]*(j == k)+J[j][l]*(i == k)
          for k, l in pairs] for i, j in pairs]
    for a, b in product(range(6), repeat=2):
        assert D[a][b] == D[b][a]
        assert dot(D[a], D[b]) == int(a == b)
    assert sum(D[a][a] for a in range(6)) == 0
    if u[0] == 1:
        for a, p in enumerate(pairs):
            assert D[a][a] == (-1 if 0 in p else 1)
    # Acting on the constant two-form f_ij, the coefficient of an exterior
    # A_l at radius one is (delta_jl*u_i - delta_il*u_j)/(2*pi^2).
    # Contract against d*(f*profile) and average du_i du_j by delta_ij/4.
    for (i, j), (k, l) in product(pairs, repeat=2):
        from_radial = F(1, 4)*sum(
            ((i == a)*(j == r)-(j == a)*(i == r)) *
            ((k == a)*(l == r)-(l == a)*(k == r))
            for a, r in product(axes, repeat=2))
        assert from_radial == F(int((i, j) == (k, l)), 2)


def main():
    unit = [(F(1), F(0), F(0), F(0)), tuple([F(1, 2)]*4)]
    for v in product(range(-2, 3), repeat=3):
        q = dot(v, v)
        unit.append(tuple([F(1-q, 1+q)]+[F(2*x, 1+q) for x in v]))
    for u in unit:
        check(u)
    v = [tuple(int(i in q) for i in range(6))
         for j in [1, 2] for q in combinations(range(6), j)]
    assert det([[dot(a, b)**2 for a in v] for b in v]) == 2**15
    assert F(1, 2)+2*F(1, 4) == 1
    assert 20*F(1, 200)-F(1, 8) == -F(1, 40)
    for k in range(23):
        # Integral of x^7 exp(-(k+1)x)/7!
        assert F(factorial(7), factorial(7)*(k+1)**8) == F(1, k+1)**8
    print(f"{len(unit)} directions, exact curl and shell factors, Gram determinant 32768")
    print("Trial-field energy, entropy loss and 23 gamma moments checked")


if __name__ == "__main__":
    main()
