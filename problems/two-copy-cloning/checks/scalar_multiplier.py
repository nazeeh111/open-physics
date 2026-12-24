"""Exact obstruction to scalar multipliers. See ROUTES.md."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

I = range(4)


def chi(i, j):
    return 1 if not i*j or i == j else -1


def triple(t):
    r = 16*t-4
    return r**3-r*r-20*r-12


def main():
    a = (-1, 1, -1, -1)
    assert all(sum(chi(i, j)*a[i] for i in I) == 2*a[j] for j in I)
    labels = [tuple(t*chi(i, k) for i in I) for k, t in product(I, (-1, 1))]
    assert a not in labels
    v = []
    for i in I:
        perm = sorted(I, key=lambda j: a[j]*chi(i, j) != a[i])
        assert [a[j]*chi(i, j)*a[i] for j in perm] == [1, 1, 1, -1]
        v.append(perm)
    assert sorted(row[3] for row in v) == list(I)
    for i in I:
        assert [sum(chi(i, j)*a[v[j][k]]*chi(j, v[j][k]) for j in I)
                for k in I] == [2*a[i]]*3 + [-2*a[i]]
    for col in I:
        assert sum(a[i]*a[col]*(i == col) for i in I) == 1
    assert sum([1, 1, 1, -1]) == 4*F(1, 2)
    # Check the two coefficients separately on (u,u,u,v).
    for x in ([1, 1, 1, 0], [0, 0, 0, 1]):
        assert all(sum(x[v[i].index(j)] for i in I) == sum(x) for j in I)
    s = F(26, 5)
    score = (2*(3*4-1) + 4*7**2/(s-1))/13
    assert score > s
    print("forced right side at 26/5", score, "gap", score-s)
    # Multiply out the determinant. The gamma^2 terms cancel,
    # leaving polynomials of degree at most three.
    for s in [F(5), F(26, 5), F(21, 4), F(6)]:
        g = 4/(s-1)
        det = (s-2-3*g)*(s+2-g)-3*g*g
        assert (s-1)*det == s**3-s*s-20*s-12
    lo, hi = F("0.57795645839224"), F("0.57795645839225")
    assert triple(lo) < 0 < triple(hi)
    print("strict bracket", lo, hi)


if __name__ == "__main__":
    main()
