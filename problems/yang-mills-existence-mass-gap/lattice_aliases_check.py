#!/usr/bin/env python3
"""Finite tests for the momentum alias comparison. No lattice simulation."""
from fractions import Fraction as F
from math import asin, acosh, atan, pi, exp, cosh


def pole(x, y, b2):
    return (x + 72) / (b2 * (x + 72)**2 + (x + 4)*y)


def main():
    n = 0
    for radius in range(1, 8):
        for other in range(1, 8):
            for nsteps in range(100, 136):
                gap = radius + other + 1
                a = gap - radius - other
                b = nsteps - gap - radius - other
                ua = F(97, 100)
                ub = F(13, 14)
                x = ua**a * ub**b
                p = b + 2*(other - radius)
                q = b + 2*(radius - other)
                assert a + p + 4*radius == a + q + 4*other == nsteps
                assert p > 0 and q > 0
                assert x*x == (ua**a*ub**p)*(ua**a*ub**q)
                n += 1
    print(f"Exact same-period reflection identities {n}")
    n = 0
    for j in range(4, 131):
        for start in range(1, (j+1)//2):
            pos = (j-1)//2-start
            assert 0 < j-2*(pos+start) <= 2
            assert 0 <= 2*(pos+start+1)-j <= 1
            # d=1, exp(-Lambda)=1/2, exp(-alpha)=1/4.
            # The tail starts at pos+1. Its norm has a fixed factor 4^start.
            tail = F(2)**(2*start-j)*F(2)**(-2*pos)
            ratio = tail / F(4)**(2*start-j)
            assert ratio == (4 if j % 2 == 0 else 2)
            n += 1
    print(f"Exact truncation parities and squared tail bounds {n}")
    n = low = 0
    for s in (F(999, 1000), F(3997, 4000), F(1999, 2000)):
        b2 = s*s/272
        for p in (F(15, 2), F(17, 2)):
            assert b2*(p*p+72)**2 > p*p+4
        for m in range(-1800, 1801):
            p = F(m, 96)
            x = p*p
            e2 = b2*(x+72)**2/(x+4)
            assert e2 == s*s + b2*(x-64)**2/(x+4)
            if e2 < 1:
                q = (p+4) % 8 - 4
                assert p != q and abs(q) < F(1, 2)
                assert e2-q*q >= s*s-F(1, 4) > F(2, 3)
                low += 1
            n += 1
    assert low
    print(f"Dispersion checks {n}, nonprincipal low modes {low}")
    n = 0
    for t in range(1, 71):
        # Parameterize the two real poles by their distances to -a.
        r = 1 + F(t, 13)
        v, u = 4 + 68*r, 4 + 68/r
        y = b2*(u+v-144)
        assert 4 < u < 72 < v and 0 < y
        left = (72-u)/(b2*(v-u))
        right = (v-72)/(b2*(v-u))
        assert min(left, right) > 0
        for x in (F(j, 3)**2 for j in range(41)):
            assert pole(x, y, b2) == left/(x+u) + right/(x+v)
            assert 1/pole(x, y, b2) == b2*(x+72)+y-68*y/(x+72)
            n += 1
    print(f"Exact two-residue and Schur complement checks {n}")
    n = 0
    for size in (6, 8, 10, 12):
        for numerator in range(1, 12):
            z = F(numerator, 13)
            const = (1-z*z)*(1-z**size)/z
            values = [z**i + z**(size-i) for i in range(size)]
            for i in range(size):
                val = (z+1/z)*values[i] - values[i-1] - values[(i+1) % size]
                assert val == (const if i == 0 else 0)
            for offset in (0, 1):
                for i in range(size//2):
                    for j in range(size//2):
                        assert values[i+j+offset] == (z**offset * z**i * z**j
                            + z**(size-offset) * z**(-i) * z**(-j))
                        n += 1
    print(f"Site and link reflection factorizations {n}")
    bound = 1 - 4*asin(1/7)/pi
    assert bound > .817
    for k in range(2, 401):
        width = acosh(k)
        assert abs(2*atan(exp(-width))-asin(1/k)) < 2e-15
        assert 0 < 1/cosh(pi**2/(4*width)) <= 1
    print(f"Floating-point check of the fraction at D/Lambda=7, {bound:.12f}")


if __name__ == "__main__":
    main()
