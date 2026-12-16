#!/usr/bin/env python3
"""Exact checks of the finite-dimensional alternating-chain calibration."""
from collections import Counter
from fractions import Fraction as Q


def check(r, n, tests):
    d = (1-r)/(1+r)
    beta = r/(1-r*r)

    def raw(i, j):
        return r**abs(i-j)

    def observed(i, j):
        return int(i == j)+beta*sum(raw(i+a, j+b) for a in (0, 1) for b in (0, 1))

    for i in range(1, n+1):
        for j in range(1, n+1):
            lhs = raw(i, j)-d*int(i == j)
            total = sum(observed(i+a, j+b) for a in (-1, 0) for b in (-1, 0))
            assert lhs == d*d*beta*total
            tests['prediction covariances'] += 1
            if i == j:
                assert lhs != d*d*beta*(total-2)
                tests['missing noise detections'] += 1
        for j in range(0, n+1):
            assert raw(i, j)+raw(i, j+1) == d*(observed(i-1, j)+observed(i, j))
            tests['bond overlaps'] += 1
    for cosine in (Q(-1), Q(-4, 5), Q(-1, 5), Q(0), Q(3, 5), Q(1)):
        denom = 1+r*r-2*r*cosine
        S = (1-r*r)/denom
        assert S/d-1 == 2*r*(1+cosine)/denom
        if cosine == 1:
            sinh2 = (1-r)**2/(4*r)
            assert S/d-1 == 1/sinh2
            tests['physical zero frequencies'] += 1
        tests['frequency bounds'] += 1


if __name__ == '__main__':
    counts = Counter()
    for n in (2, 4, 9):
        for j in range(1, 13):
            check(Q(j, j+1), n, counts)
    print(sorted(counts.items()))
