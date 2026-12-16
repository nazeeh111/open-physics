#!/usr/bin/env python3
"""Rational controls on the weak-square lift and the nested-coordinate tail."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import factorial


def check_remainder():
    hit = exact = omitted = 0
    for count in range(2, 13):
        for a in combinations_with_replacement((0, 1, 2, 5, 15), count):
            basis = [1]+[0]*6
            for x in a:
                for j in range(6, 0, -1):
                    basis[j] += x*basis[j-1]
            for power in (2, 6):
                majorant = factorial(power)*basis[power]
                assert sum(a[:-(power-1)])**power <= majorant
                if sum(a[:-(power-1)])**power == majorant:
                    exact += 1
                n = count-power+2
                if n > 0 and sum(a[:n])**power > majorant:
                    omitted += 1
                hit += 1
    assert omitted and exact
    print("Remainder bounds, equalities, failures on retaining an extra term:", hit, exact, omitted)


def check_grid():
    hit = incomplete = 0
    for n in range(1, 70):
        h = sum(F(1, i+1) for i in range(n+1))
        s = sum(F(1, (1+max(i,j))*(1+j)) for i in range(n+1) for j in range(n+1))
        diag = sum(F(1, (j+1)**2) for j in range(n+1))
        assert s == h+(h*h-diag)/2
        assert s <= h+h*h/2
        real = sum(F(1, (1+max(i,j))*(1+j)) for j in range(n+1) for i in range(n+1-j))
        assert real <= s
        if real > h:
            incomplete += 1
        hit += (n+1)**2
    assert incomplete
    print("Nested-coordinate grid terms, grids exceeding one harmonic sum:", hit, incomplete)


def check_geometric_means():
    count = 0
    for scales in range(1, 26):
        for first in range(6):
            u = sum(F(1, 2**j) for j in range(first,first+scales))
            assert u*u <= F(4,4**first)
            count += 1
    print("Geometric-square bounds:", count)


if __name__ == "__main__":
    check_remainder()
    check_grid()
    check_geometric_means()


def check_angles():
    # Vertical segments disprove the bound from projected distance
    # alone. Summing samples at the unit points already grows with R.
    for r in (8, 16, 32, 64, 128):
        dist = 3
        assert sum(F(1, dist**2) for _ in range(r)) * dist == F(r, dist)

    def inner(x, y):
        return sum(i*j for i,j in zip(x,y))

    def h(a, b):
        return inner(a[:-1],b[:-1])

    def determinant(a,b,ip):
        return ip(a,a)*ip(b,b)-ip(a,b)**2

    from itertools import product
    rows = list(product((-1,0,1), repeat=5))
    hit = skipped = 0
    for a, b in product(rows, repeat=2):
        dh = determinant(a,b,h)
        if not dh:
            skipped += int(determinant(a,b,inner)>0)
            continue
        # Ratio of squared area after horizontal projection. At most
        # one singular value changes under a codimension-one projection.
        da = determinant(a,b,inner)
        angle = F(dh,da)
        vertical = F(a[-1]**2*inner(b,b)+b[-1]**2*inner(a,a)
                     -2*a[-1]*b[-1]*inner(a,b),da)
        assert angle == 1-vertical and 0<angle<=1
        hit+=1
    print("Projected plane angles and nondegenerate vertical planes:",hit,skipped)


if __name__ == "__main__":
    check_angles()
