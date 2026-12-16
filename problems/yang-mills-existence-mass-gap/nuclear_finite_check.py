#!/usr/bin/env python3
"""Finite arithmetic controls for the four-cut argument and dual trace test."""
from fractions import Fraction as Q
from math import prod
from random import Random
from itertools import product

RNG = Random(711274)


def cuts():
    labels = list(product(range(2), repeat=4))
    ntest = 0
    for y in labels:
        active = set(labels)
        for i in range(4):
            current = {x for x in active if x[i] == y[i]}
            assert len(current)*2 == len(active)
            active = current
        assert active == {y}
        ntest += 1
    for d in range(0, 257):
        error = d+1
        for k in (2, 3, 4):
            error = d+1 + d*error
            assert error <= (d+1)**k
            ntest += 1
    return ntest


def exponent():
    # In log units with all additive constants equal to a single finite cost A.
    strict = 0
    for a, ratio, z in product([Q(1), Q(101, 7), Q(10**12)],
                               [2048, 3072, 4096], range(9, 301)):
        log_n = z*a
        vE = log_n/16
        log_rank = 2*vE + a
        assert 4*log_rank < log_n
        lhs = 8*log_n + 4*log_rank - ratio*vE/2
        assert lhs <= (9-Q(ratio, 32))*log_n
        assert lhs < -32*log_n
        strict += 1
    return strict


def duality():
    # Rank-one integral T = sum a_i ⊗ h_i µ_i against U.
    tests = 0
    for n, d in product(range(1, 8), repeat=2):
        for _ in range(12):
            def unit(m):
                x = [RNG.randrange(-10, 11) for _ in range(m)]
                return [Q(z, max(sum(map(abs, x)), 1)) for z in x]

            terms = [(unit(n), unit(d), RNG.randrange(-9, 10)) for _ in range(9)]
            test = [unit(d) for _ in range(n)]
            cost = sum(abs(z) for a, h, z in terms)
            pairing = sum(z*sum(a[j]*test[j][k]*h[k]
                                for j in range(n) for k in range(d))
                          for a, h, z in terms)
            op = [[sum(z*h[k]*a[j] for a, h, z in terms)
                   for j in range(n)] for k in range(d)]
            trace = sum(op[k][j]*test[j][k]
                        for j in range(n) for k in range(d))
            assert trace == pairing and abs(trace) <= cost
            tests += 1
    return tests


if __name__ == "__main__":
    print(cuts(), "intersection and recursion checks")
    print(exponent(), "exponent checks")
    print(duality(), "trace duality tests")
