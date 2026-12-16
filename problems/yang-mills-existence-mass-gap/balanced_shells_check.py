"""Exact finite controls for Balanced events on arrays of Wilson shells.

No simulation of a field theory is used. Run with the standard library.
"""
from fractions import Fraction as F
from itertools import product
from math import ceil
from random import Random


def exponents(e):
    """Compare powers of T. No floating arithmetic or asymptotic constants."""
    p = 4*ceil(50/e)
    g, b = 1-e/4, 1-e/8
    n = 2+e
    m = 4*n
    diagonal, pairs = -8*g-m, -12-2*n
    assert diagonal == pairs == -16-2*e
    qmin = -16+4*g
    amplitude = -m/2 + m/p - 2*g
    chance = amplitude - qmin/2 + e/2
    assert chance < -2*e/5 and (p//2)*chance + 2 < 0
    assert -4*g - m - qmin == -2*e
    assert F(96,1)/e*(1-b) > 16-8*g
    assert 0 < g < b < 1
    # Every fixed loss in n below 2 invalidates the pair saving.
    assert -12-2*(2-e/100) > -16


def moments():
    # Pair scale. u is the bottom of a dyadic spectral slice (u,2u].
    # A first moment C T^{-10}(2u)^3 gives mass C T^{-10} 8u^2.
    for T in (1,2,3,7,17,97):
        for depth in (1,2,4,13,41):
            A = F(T**3,T**13)
            us = [F(1,T*2**k) for k in range(1,depth+1)]
            weighted = [A*(2*u)**3 for u in us]
            upper = sum(v/u for u,v in zip(us,weighted))
            assert upper == F(8,3*T**12)*(1-F(1,4**depth))
            assert upper < 3*F(1,T**12)

def residual():
    # Independent residual signs and a common hidden sign have the same
    # single-component moments. Only the former satisfy the singleton step.
    total = 0
    for n in range(2,10):
        sums = [sum(x) for x in product((-1,1),repeat=n)]
        fourth = F(sum(t**4 for t in sums),n*n*len(sums))
        assert fourth == 3-F(2,n)
        assert n*n > fourth
        for multiplicities in ((2,), (3,3), (2,2,2), (4,2)):
            # D_i = 1/√n; dropping distinctness counts n^k products.
            assert n**(2*len(multiplicities)) <= n**sum(multiplicities)
            total += 1
    return total


def gram(seed):
    # A concrete near-Brownian covariance with arbitrary cell-dependent
    # errors from a coherent rank-one perturbation. Test regression.
    rng = Random(seed)
    m = 13
    e = F(1,1000)
    v = sorted([F(rng.randint(100,198),100) for _ in range(m)],reverse=True)
    z = [F(rng.randint(-8,8),8) for _ in range(m)]
    def K(i,j):
        return v[max(i,j)] + e*z[i]*z[j]
    q = [K(i,i) for i in range(m)]
    V = [max(q[j:]) for j in range(m)]
    a = [K(i,m-1)/q[-1] for i in range(m)]
    for i,j in product(range(m),repeat=2):
        assert abs(K(i,j)-V[max(i,j)]) <= 2*e
        assert abs(a[i]-1) <= 2*e
        before = q[i]+q[j]-2*K(i,j)
        after = before - (a[i]-a[j])**2*q[-1]
        assert 0 <= after <= before <= abs(V[i]-V[j])+6*e
    return m*m

def record(seed):
    # Geometric sample averages for two fields; avoid logs exactly by
    # exponentiating. Arbitrary monotone data include repeated radii.
    rng = Random(seed)
    T = 100
    losses = [[rng.randrange(40) for _ in range(T)] for _ in range(2)]
    V = [sorted(row,reverse=True) for row in losses]
    def v(i):
        return F((1+V[0][i])*(1+V[1][i]),1)
    k = max(range(T),key=lambda i: (1+i)**64*v(i))
    for i in range(k+1):
        assert 1 <= v(i)/v(k) <= F(k+1,i+1)**64
    return k+1


if __name__ == "__main__":
    for i in range(1,1024):
        exponents(F(i,1024))
    moments()
    rr = residual()
    gg = sum(gram(i) for i in range(16))
    records = sum(record(i) for i in range(20))
    print(f"1023 exponent choices, 30 dyadic controls, {rr} residual,"
          f" {gg} Gram and {records} record comparisons passed")


    # A weighted kernel. The Hilbert--Schmidt bound is stable under zeros
    # and highly unequal coefficients; entrywise squares must be symmetric.
    rng = Random(33242135)
    for n in range(2,20):
        v = [F(rng.randrange(-7,8),rng.randrange(1,31)) for _ in range(n)]
        K = [[F(1,abs(i-j)**3) if i!=j else 0 for i in range(n)] for j in range(n)]
        h2 = sum(abs(v[i]*v[j])*K[i][j]**2 for i,j in product(range(n),repeat=2))
        assert h2 <= sum(u*u for u in v)*max(sum(k*k for k in row) for row in K)
    for i in range(1,400):
        e = F(i,400)
        p = 4*ceil(50/e)
        l = 4*p + 8/e
        assert 1+p*e/2-l*e/4 <= -1
        assert -2*(1-e/4) - (4+2*e) + 8-2*(1-e/4) == -e
    # The disagreement indicator at either end is bounded by the event
    # of any disagreement against the fixed reference coordinate.
    count = 0
    for seq in product((0,1),repeat=7):
        for i,j in product(range(7),repeat=2):
            assert (seq[i]!=seq[j]) <= any(b!=seq[-1] for b in seq)
            count += 1
    print(f"18 weighted kernels, 399 word-rate exponents and {count} binary controls passed")
