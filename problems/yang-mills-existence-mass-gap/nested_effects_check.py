#!/usr/bin/env python3
"""Rational coefficient and adversarial checks for nested-effects.tex.

Uses the standard library. These are checks of selected consequences of the
analytic estimates, not a finite-dimensional simulation of a local net.
"""
from fractions import Fraction as Q
from math import isqrt
from itertools import product


def require(test, label):
    if not test:
        raise AssertionError(label)


def tail_certificate(R, cutoff):
    # For l >= 0, 2^(l/2) >= 1+l/3 by Bernoulli.
    # 4 sqrt(j+3) <= 8 sqrt(j+1).  Replace exp(-x) by 2^(-x).
    base = Q(2, 5) * isqrt(R // 2)
    if base - 8 < 256 or base / 3 < cutoff:
        return False
    # Exactly 2m+1 integers j>=0 have m <= sqrt(j+1) < m+1.
    t = Q(1, 2**256)
    return 4 * (2 * t / (1-t)**2 + t / (1-t)) < 1


def modulation(sign):
    # Equal bins. Test input and output endpoints, including the two extreme
    # transfers. The modulation must preserve the desired rectangular block.
    for j, n in product(range(5), (3, 5, 8, 15)):
        high = 1 + Q(1, 2**j)
        low = 1 + Q(1, 2**(j+1))
        w = low / n
        for i, k in product(range(n), repeat=2):
            lam = sign * (i-k) * w
            if not (k*w + lam == i*w and i*w - lam == k*w):
                return False
            if high - max((k+1)*w + lam, (i+1)*w - lam, abs(lam)) < high-low:
                return False
    return True


def exponents(gained_factors):
    # n ~ r^z, L ~ r^p. Fourier inversion requires p>=1+2z.
    # The gradient estimate needs (1+p)/2 >= 2-gained_factors*z.
    z = Q(1, gained_factors+1)
    p = 1 + 2*z
    require((1+p)/2 == 2-gained_factors*z, 'ball radius')
    chord = 2/(1+p)
    cost = 2-chord
    require(cost == chord*p, 'chord balance')
    return z, p, chord, cost, cost/(cost-1)


def check():
    require(tail_certificate(2**22, 64), 'time tail')
    require(not tail_certificate(1, 64), 'insufficient averaging passed')
    require(modulation(1), 'shifted bins or reflected adjoint')
    require(not modulation(-1), 'wrong time frequency passed')
    # Smallness sufficient for the coarsened induction in NestedEffects.lean.
    for C in (1, 3, 2**90):
        b = Q(32**5, C * 33**6 * 2**160)
        for j in (0, 1, 3, 17, 64):
            m = Q(32) * b / 2**(32*j)
            rhs = C * 2**(24*j) * (m+b/2**(32*j))**6
            require(rhs <= (m/2**32)**5, 'quintic induction')
            if j:
                require(C*2**(33*j)*(m+b/2**(32*j))**6 > (m/2**32)**5,
                        'supercritical recurrence went undetected')
    # The interpolation proof uses the product of BOTH factors of 1/n.
    require(exponents(2) == (Q(1,3), Q(5,3), Q(3,4), Q(5,4), 5),
            'detector, chord and weight exponents')
    require(exponents(1)[1] == 2 and exponents(0)[1] == 3, 'sensitivity')
    # The growth estimate fails if the power-five term in v is discarded.
    for i,j in product(range(20),repeat=2):
        u,v = Q(i,7), Q(j,11)
        require((u+v)**5-u**5 <= 40*u**4*v+40*v**5, 'weight increment')
    require((0+1)**5 > 40*0**4, 'lost pure shift went undetected')
    print('PASS: gap iteration, time tail, signed energy transfers, detector and weight exponents')
    print('PASS: adverse time width, wrong frequency, excess recurrence growth, lost factors')


if __name__ == '__main__':
    check()
