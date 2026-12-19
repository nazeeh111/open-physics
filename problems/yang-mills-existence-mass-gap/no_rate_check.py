#!/usr/bin/env python3
"""Finite stress tests of the spatially averaged cut argument.

Exact arithmetic below concerns the abstract identities in the proof.
The two-state control has no Wilson or continuum interpretation.
"""
from fractions import Fraction as F
from itertools import product
from math import cos, log, sin, pi


def fejer(m, q):
    return max(F(0), 1 - F(abs(q), m))


def de_la_vallee(m, q):
    return 2 * fejer(2*m, q) - fejer(m, q)


def reproduce():
    # Check on each Fourier exponential including absence of nonzero
    # aliases, then check the constant upper bound for discrete averaging.
    checked = 0
    for m in range(1, 41):
        N = 8*m
        assert sum(fejer(m, i*N) for i in range(-2, 3)) == 1
        assert sum(fejer(2*m, i*N) for i in range(-2, 3)) == 1
        for j in range(-m, m+1):
            grid = {q: de_la_vallee(m, q)
                    for q in range(-2*m+1, 2*m) if (j-q) % N == 0}
            assert grid == {j: 1}
            checked += 1
    return checked


def strip():
    # On the slit, integrate the singular log by bounding it below by
    # nearby values. Off the slit test the pointwise Green lower estimate.
    count = 0
    for i in range(1, 250):
        x = i / 498
        for j in range(1, 62):
            v = 0.25 + j / 1240
            if abs(x-v) < 1e-9:
                continue
            u, d = sin(pi*(x+v)/2), sin(pi*(x-v)/2)
            y = sin(pi*x) * sin(pi*v)
            assert abs((u*u-d*d)-y) < 1e-13
            assert log(abs(u/d)) + 1e-13 >= x*sin(pi/4)
            count += 1
    return count


def spatial_test():
    # R^4 times the l1 count of the inverse fourth power outside R.
    # The second power costs order R^2 M to horizon M.
    count = 0
    for R in (2, 4, 8, 16):
        for M in (8*R, 40*R):
            first = sum(F((2*r+1)**3-(2*r-1)**3, r**2) for r in range(R, M))
            second = sum(F((2*r+1)**3-(2*r-1)**3, r**4) for r in range(R, M))
            assert first >= 24*(M-R)
            assert second * R**4 <= 52 * R**3
            count += 1
    return count


def spin(positions, p, n):
    # E product of spins in a symmetric two-state Markov cycle.
    positions = sorted(i % n for i in positions)
    if len(positions) % 2:
        return F(0)
    k = sum(b-a for a,b in zip(positions[::2], positions[1::2]))
    return (p**k+p**(n-k))/(1+p**n)


def time_check():
    # d=1. Moving node zero moves the first F and no translated copy.
    # s_i divided by log(p) equals e_{i-1} - e_i for edge derivative
    # e_j(x,y)=p*(xy)/(1+p*(xy)).
    count = 0
    for p,k,n in product((F(1,3), F(1,2), F(4,5)), (3, 5), (96, 128)):
        L = 4*(k+1)
        B = [(1,(0,k)), (-2,(L,L+k)), (1,(2*L,2*L+k))]
        assert sum(w*spin(ids,p,n) for w,ids in B) == 0
        # Correlation is independent of x for the axis-only control.
        # Time-strip and x-strip bounds do not suffice for the variance.
        V = sum(a*b*spin(x+y,p,n) for a,x in B for b,y in B)
        assert V > 1
        assert n**3 * V > n**3

        def cut(boxes, idx):
            # e_j(x,y)=(-p^2+p*xy)/(1-p^2).
            return sum(w*p/(1-p*p)*(spin(ids+(idx-1,idx),p,n)
                                   -spin(ids+(idx,idx+1),p,n)) for w,ids in boxes)
        true = (-p**k+p**(n-k))/(1+p**n)
        assert cut(B,0) == true < 0
        active = [i for i in range(n) if i not in (k,L,L+k,2*L,2*L+k)]
        assert sum(cut(B,i) for i in active) == true
        # Activating every translated F gives zero instead.
        assert sum(cut(B,i) for i in (0,L,2*L)) == 0
        # Orthogonal exterior scores and correct sign of convexity step.
        for i in range(n):
            if i not in (0,k,L,L+k,2*L,2*L+k):
                assert cut(B,i) == 0
        drop = spin((0,k),p,n) - spin((0,k+1),p,n)
        assert 0 < drop <= (-float(true))*(-log(float(p)))
        count += 1
    return count


if __name__ == '__main__':
    print("Exact reproduced Fourier modes", reproduce())
    print("Strip Green-function evaluations", strip())
    print("Shell sums", spatial_test())
    print("Independent two-state cycle identities and axis-only countertest", time_check())
