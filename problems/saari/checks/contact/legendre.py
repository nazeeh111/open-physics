#!/usr/bin/env python3
"""Exact finite checks for the arbitrary-N contact construction.

The Legendre polynomials here come directly from the binomial expansion,
not from the three-term recurrence used in the proof. Polynomial division
tests the identities at *every* zero of P_m without numerical root finding.
This is a regression test, not an induction proof or a trajectory enclosure.
"""
from fractions import Fraction as Q
from math import factorial
import argparse


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return tuple(a)


def add(a, b):
    out = [Q(0)] * max(len(a), len(b))
    for p in (a, b):
        for i, x in enumerate(p):
            out[i] += x
    return trim(out)


def mul(a, b):
    if not a or not b:
        return ()
    out = [Q(0)] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return trim(out)


def scale(p, s):
    return trim([s*x for x in p])


def sub(a, b):
    return add(a, scale(b, -1))


def division(a, b):
    assert b
    rem = a
    quo = [Q(0)] * max(0, len(a)-len(b)+1)
    while len(rem) >= len(b):
        i = len(rem)-len(b)
        quo[i] = rem[-1]/b[-1]
        rem = sub(rem, (Q(0),)*i+scale(b, quo[i]))
    return trim(quo), rem


def inverse_mod(a, mod):
    u, v = mod, a
    y, z = (), (Q(1),)
    while v:
        q, rem = division(u, v)
        u, v, y, z = v, rem, z, sub(y, mul(q, z))
    assert len(u) == 1
    inv = scale(y, 1/u[0])
    assert division(mul(inv, a), mod)[1] == (1,)
    return inv


def legendre(k):
    out = [Q(0)] * (k+1)
    for j in range(k//2+1):
        out[k-2*j] = Q((-1)**j*factorial(2*k-2*j),
                       2**k*factorial(j)*factorial(k-j)*factorial(k-2*j))
    return tuple(out)


def rank(rows):
    basis = {}
    for row in rows:
        a = list(map(Q, row))
        for i, x in enumerate(a):
            if not x:
                continue
            if i not in basis:
                basis[i] = [v/x for v in a]
                break
            a[:] = [v-x*w for v, w in zip(a, basis[i])]
    return len(basis)


def check(n):
    p, r = n-1, n-2
    assert r >= 1
    m = 3*r
    lo, hi = 2*p-1, 4*r-1
    assert (lo, hi) == (m-r+1, m+r-1)
    P = [legendre(k) for k in range(hi+2)]
    inv = inverse_mod(P[m-1], P[m])

    def residue(a):
        return division(mul(inv, a), P[m])[1]

    # Directly differentiate the polynomial, then compare the two Jacobian
    # columns after the changes of basis from the proof.
    reduced = {k: residue(P[k]) for k in range(lo, hi+2)}
    rows = []
    for k in range(lo, hi+1):
        deriv = tuple(j*P[k][j] for j in range(1, k+1))
        h = mul((Q(1), Q(0), Q(-1)), deriv)
        a = reduced[k]
        b = residue(sub(mul((Q(0), Q(1)), P[k]), scale(h, Q(1, k+1))))
        assert b == reduced[k+1]
        assert len(a) == abs(k-m) and len(a) < r
        assert len(b) <= r
        rows.append(a+(0,)*(r-len(a))+b+(0,)*(r-len(b)))
    assert rank(rows) == 2*r-1
    assert len(reduced[hi+1]) == r
    leading = reduced[hi+1][-1]
    assert leading < 0
    # For the low derivatives use actual circular speeds at radii i^2,
    # so that the two response matrices have rational entries.
    a = [Q(i*i) for i in range(1, p+1)]
    even = [[4*x**2*(-1)**k*x**(-3*(k+1)) for x in a] for k in range(p)]
    odd = [[2*x*(-1)**k*x**(-3*k) for x in a] for k in range(p)]
    assert rank(even) == rank(odd) == p
    assert len(rows)+2*p+1 == hi+3 == 4*n-6
    print(f"N={n:2}  low rank {2*p:2}  Legendre rank {len(rows):2}  "
          f"first change {4*n-6:2}  upper multiplier {leading}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("counts", type=int, nargs="*")
    args = parser.parse_args()
    for n in args.counts or range(3, 13):
        check(n)
    print("PASS exact coefficient, rank and first surviving moment checks")
