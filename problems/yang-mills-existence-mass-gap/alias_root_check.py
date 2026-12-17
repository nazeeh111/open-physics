#!/usr/bin/env python3
"""Rational adverse aliases, two-axis residues and a numerical barrier probe."""
from fractions import Fraction as F
from math import acosh, asin, atan, exp, pi

P, sigma = F(8), F(999, 1000)
b = sigma/(2*P)


def energy(p):
    return b*(abs(p)+P*P/abs(p))


def main():
    assert energy(P) == sigma < 1
    assert min(energy(P-F(1,2)), energy(P+F(1,2))) > 1
    n = low = 0
    for j in range(-4096, 4097):
        if j == 0:
            continue
        p = F(j, 128)
        e = energy(p)
        fold = (p+P/2) % P-P/2
        assert e >= sigma
        if e < 1:
            assert p != fold and abs(fold) < F(1, 2) < e
            low += 1
        n += 1
    assert low
    print(f"Exact folded-cone probes: {n}, including {low} low nonzero aliases")
    n = 0
    for j in range(1, 41):
        r = 1+F(j, 17)
        lo, hi = P/r, P*r
        omega = b*(hi-lo)
        a = (P*P-lo*lo)/(hi*hi-lo*lo)
        assert 0 < a < 1
        for k in range(51):
            t = F(k, 3)**2
            raw = (t+P*P)/(t*omega**2+b**2*(t+P*P)**2)
            mixed = (a/(t+lo*lo)+(1-a)/(t+hi*hi))/b**2
            assert raw == mixed
            n += 1
    print(f"Exact positive-residue identities: {n}")
    assert 1-4*asin(1/7)/pi > .817
    for k in range(7, 1001):
        x = exp(-acosh(k))
        assert abs(2*atan(x)-asin(1/k)) < 1e-14
    print(f"Numerical barrier fraction at 7: {1-4*asin(1/7)/pi:.12f}")


if __name__ == "__main__":
    main()
