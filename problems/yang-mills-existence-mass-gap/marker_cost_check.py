"""Exact finite check of the polynomial degree comparison in marker-cost.tex.

All inequalities use rationals. The finite check concerns the uniform conserved
coordinate model with physical lag T=256, shift tau=1 and maximum degree n=48.
"""

from fractions import Fraction as Q
from math import comb, factorial


def laguerre(n, t):
    """Monomial coefficients of L_n^(2)(t*x)."""
    return [Q((-t)**j * comb(n + 2, j + 2), factorial(j)) for j in range(n + 1)]


def square(poly):
    coeffs = [Q(0)] * (2 * len(poly) - 1)
    for i, a in enumerate(poly):
        for j, b in enumerate(poly):
            coeffs[i + j] += a * b
    return coeffs


def check():
    t, n = 256, 48
    r = Q(1, 3)
    assert r / (1 + r)**2 == Q(n, t)
    # Alternating series bounds for e^(-1).
    hi = sum(Q((-1)**j, factorial(j)) for j in range(19))
    lo = hi - Q(1, factorial(19))
    assert 0 < lo < hi < Q(1, 2)
    # Cauchy and row-sum bound for every marker of degree at most n.
    # (1-e^(-x))^2 >= x^2/4, and 2*t*r/(1+r) = 128.
    assert 2 * t * r / (1 + r) == 128
    universal = (1 - Q(4 * n + 6, t)) * (1 - r)**6 * r**(2*n) * lo**128 / (4 * t**3)
    p = laguerre(n, t)
    coeffs = square(p)
    norm = sum(c / (j + 1) for j, c in enumerate(coeffs))
    weight = sum(c * Q(factorial(j + 2), t**(j + 3)) for j, c in enumerate(coeffs))
    assert weight == Q((n + 1) * (n + 2), t**3)
    assert (n + 1)**2 * norm >= sum(p)**2
    # D_T(p/||p||) <= Q(p)/||p||^2 from (1-e^(-x))^2 <= x^2.
    witness = weight / norm
    alpha = Q(2*n, t)
    assert alpha + Q(1, t) <= 1
    # Restrict the normalized power-marker integral to [alpha,alpha+1/t].
    power = Q(2*n + 1, 4*t) * alpha**(2*n+2) * lo**(2*n+1)
    # A sharper independent lower bound via integrated Christoffel kernels.
    trace = Q(0)
    for k in range(n + 1):
        ck = square(laguerre(k, t))
        nk = sum(c / (j + 1) for j, c in enumerate(ck))
        trace += nk * Q(t**3, (k+1)*(k+2))
    sharper = (1 - Q(4*n+6, t)) / (4*trace)
    assert universal > Q(1, 10**111)
    assert universal < sharper <= witness
    assert sharper > Q(3, 10**102)
    assert witness < Q(7, 10**101)
    assert power > Q(1, 10**85)
    assert 10**15 * witness < power
    print("T=256, n=48, tau=1. Exact rational bounds:")
    print("3e-102 < optimum <= normalized Laguerre value < 7e-101")
    print("normalized power value > 1e-85")


if __name__ == "__main__":
    check()
