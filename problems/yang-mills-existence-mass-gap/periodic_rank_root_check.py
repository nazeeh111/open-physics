#!/usr/bin/env python3
"""Exact finite certificates for common spatial momentum and sign controls.

No Wilson energy level is estimated. The time perturbation calculation bounds
all spectral values through an analytic uniform estimate on [0, infinity).
"""

from fractions import Fraction as Q
from itertools import product
from math import comb


def multiply(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def power(a, n):
    r = [[Q(i == j) for i in range(len(a))] for j in range(len(a))]
    for _ in range(n):
        r = multiply(r, a)
    return r


def matrix_test():
    # Translation walk on Z_4, spectrum 1,1/2,1/4,1/2.
    p = [[Q((9, 3, 1, 3)[(x-y) % 4], 16) for y in range(4)] for x in range(4)]
    psi = [[Q(1, 4)]*4 for _ in p]
    ncases = 0
    for n, l in product((8, 14, 22, 30), (1, 2, 4, 6)):
        long = power(p, n-l)
        short = power(p, l)
        z = 4*power(p, n)[0][0]
        r = 4*long[0][0]/z
        assert r > 1
        dom = long[0][0]/z
        # Translation transitivity makes ζ constant and the product exact.
        delta = [[(long[x][y]/z-psi[x][y])*short[x][y] for y in range(4)]
                 for x in range(4)]
        assert sum(map(sum, delta)) == 0
        tv = sum(abs(x) for row in delta for x in row)
        assert tv <= 2*(r-1)
        assert all(long[x][y]/z <= dom for x, y in product(range(4), repeat=2))
        for f in product((-1, 0, 1), repeat=4):
            corr = [sum(delta[x][y]*f[x]*f[(y+j) % 4]
                        for x, y in product(range(4), repeat=2)) for j in range(4)]
            assert corr[1] == corr[3]
            coeff = [(corr[0]+2*corr[1]+corr[2])/4,
                     (corr[0]-corr[2])/4,
                     (corr[0]-2*corr[1]+corr[2])/4,
                     (corr[0]-corr[2])/4]
            assert sum(map(abs, coeff)) <= tv
            ncases += 1
    print(f"Exact Fourier L1 error: {ncases} joint path and translated mark tests")


def boxes():
    # Suppose k test failures each consume c/L³ from that test's ℓ¹
    # error. The condition on the sum of the budgets is sharp.
    good = 0
    for n, k in product(range(1, 8), range(1, 4)):
        for sizes in product(range(n+1), repeat=k):
            # Consecutive cyclic blocks realize worst possible union size.
            bad = set()
            start = 0
            for size in sizes:
                bad.update((start+j) % n for j in range(size))
                start += size
            assert n-len(bad) == max(n-sum(sizes), 0)
            if sum(sizes) < n:
                assert len(bad) < n
            good += 1
    # Pointwise o(1) of Fourier coefficients (unscaled) is inadequate.
    # Each of the two fields below misses a different half on every grid.
    for l in (2, 8, 32, 128):
        n = l**3
        assert n % 2 == 0
        assert Q(n//2, n) == Q(1, 2)
        assert Q(1, n) == Q(1, l**3)
    print(f"Exact common-grid tests: {good} sharp union counts plus alternating countertests")


def sign_tests():
    # Uniform bounds for a surrogate q(E) = 1/16-(exp(-E)-1/2)^2.
    # Subtract 1/64 before rounding. At the center there is positive slack.
    slack = Q(1, 64)
    cases = 0
    for n in (64, 128, 256, 512):
        for j in range(n+1):
            x = Q(j, n)
            q = Q(1, 16)-(x-Q(1, 2))**2-slack
            # Constants + x - x² correspond to two positive time differences.
            assert q == -Q(3, 16)-slack+x-x*x
            if not (Q(1, 4) < x < Q(3, 4)):
                assert q <= -slack
            if x == Q(1, 2):
                assert q >= 2*slack
            cases += 1
    # Relative to the actual rounded earlier factor, elapsed times shift
    # by at most 2h. Use sup_E E exp(-tE) <= 1/t and a rational margin.
    for h in (Q(1, 1024), Q(1, 2048), Q(1, 4096)):
        assert sum(2*h/(t-2*h) for t in (1, 2)) < slack/2
    # Without an earlier factor, arbitrarily small perturbations of the
    # slowest time can expose a wrong sign in a vanishing tail.
    for n in (10, 100, 1000):
        # -(exp(-E)-exp(-(1+1/n)E)) + a perturbation of 2/n
        x = Q(1, 2)
        assert -x**n+x**(n+1) < 0
        assert -x**(n+2)+x**(n+1) > 0
    print(f"Exact sign probes: {cases} grid values, 3 global rounding certificates and 3 tail failures")


def truncated_tail():
    # The lazy walk below on Z_4 has eigenvalues 1, 2/3, 1/3, 2/3.
    # Drop only the alternating line. The low kernel can have negative
    # entries even though it is positive semidefinite.
    p = [[Q((2, 1, 0, 1)[(x-y) % 4], 6) + Q(int(x == y), 3)
          for y in range(4)] for x in range(4)]
    tests = 0
    negative = 0
    for total in range(2, 29):
        for length in range(1, total//2+1):
            m = total-length
            short = power(p, length)
            long = power(p, m)
            z = 4*power(p, total)[0][0]
            prob = Q(1, 3)**total/z
            high = [[(-1)**(x+y)*Q(1, 4)*Q(1, 3)**m
                     for y in range(4)] for x in range(4)]
            low = [[long[x][y]-high[x][y] for y in range(4)] for x in range(4)]
            diag = low[0][0]
            negative += int(min(map(min, low)) < 0)
            assert all(v <= diag for row in low for v in row)
            tv = sum(short[x][y]*abs(high[x][y]) for x, y in product(range(4), repeat=2))/z
            assert tv*tv <= prob
            gap = sum(short[x][y]*(diag-low[x][y]) for x, y in product(range(4), repeat=2))/z
            assert gap == 4*diag/z-(1-prob)
            assert 0 <= gap <= (Q(3, 2)**length-1)*(1-prob)
            tests += 1
    assert negative
    # Large degeneracy E=l and N=2l. The Gibbs probability tends to
    # zero while a backward shift by one can have diverging cost.
    # Use natural energy E=2l*log(2), degeneracy 2^(4l²-l).
    for l in (2, 4, 8, 16, 32):
        deg = 2**(4*l*l-l)
        q = Q(1, 2**(2*l))
        z = 1+deg*q**(2*l)
        ptail = deg*q**(2*l)/z
        assert ptail < Q(1, 2**l)
        assert (1+deg*q**(2*l-1))/z >= 2**(l-1)
        assert (1+deg*q**(2*l+1))/z >= 1-Q(1, 2**l)
    print(f"Exact tail truncation: {tests} cuts, {negative} signed low kernels, 5 large-entropy tests")


if __name__ == "__main__":
    matrix_test()
    boxes()
    sign_tests()
    truncated_tail()
