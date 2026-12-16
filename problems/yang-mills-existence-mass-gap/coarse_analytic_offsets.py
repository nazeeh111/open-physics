#!/usr/bin/env python3
"""Exact controls for extrapolating mixed T00 correlations from generic offsets."""
from fractions import Fraction as F
from math import factorial, isqrt, prod


def radii2(L):
    q = [j*j + k*k + 1 for j in range(1,L+1) for k in range(1,isqrt(j)+1)]
    assert q == sorted(set(q)) and q[-1] < (L+1)**2
    return q


def coefficients(q):
    # Combined weights at the two signed nodes, in units a=1.
    return [F(prod(z for z in q if z != x),prod(z-x for z in q if z != x)) for x in q]


def exact(L):
    q = radii2(L)
    w = coefficients(q)
    N = len(q)
    for j in range(N):
        assert sum(c*x**j for x,c in zip(q,w)) == (1 if not j else 0)
    assert sum(c*x**N for x,c in zip(q,w)) == (-1)**(N-1) * prod(q)
    assert sum(map(abs,w)) <= F((2*(L+1)**2)**(N-1),factorial(N-1))
    return N


if __name__ == "__main__":
    print("exact interpolation degrees checked", sum(exact(L)+1 for L in range(1,17)))
    for b in (1,2,3,4,8):
        lo = 1
        while True:
            q = radii2(lo)
            if 2 * (b*(lo+1))**(2*len(q)) <= factorial(2*len(q)):
                break
            lo *= 2
        print("dimensionless energy bound, side limit, offsets", b, lo, len(q))
