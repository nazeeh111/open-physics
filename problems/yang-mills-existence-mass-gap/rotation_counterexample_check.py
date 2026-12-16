#!/usr/bin/env python3
"""Exact finite checks of the scalar-Proca improvement. Standard library only."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt


def check_superpotential():
    triples = list(product(range(4), repeat=3))
    count = 0
    for a, i, j in triples:
        if i >= j:
            continue

        def current(x, y, z):
            return int(x == a) * (int((y, z) == (i, j)) - int((y, z) == (j, i)))

        def b(x, y, z):
            return Q(current(x, y, z) + current(y, z, x) - current(z, x, y), 2)

        for x, y, z in triples:
            assert b(x, y, z) == -b(y, x, z)
            assert b(x, y, z) - b(x, z, y) == current(x, y, z)
            assert -b(y, 0, z) + b(z, 0, y) == current(0, y, z)
        count += 1
    assert count == 24
    print(f"Checked {count} independent antisymmetric current components and all indices.")


def check_modes():
    m = Q(3)
    count = 0
    for p in product(range(-6, 7), repeat=3):
        E2 = m*m + sum(x*x for x in p)
        E = isqrt(E2.numerator)
        if E*E != E2:
            continue

        def eps(j, r):
            if j == 0:
                return -p[r-1]/m
            return int(j == r) + p[j-1]*p[r-1]/(m*(E+m))

        for r in (1, 2, 3):
            assert E*eps(0,r) + sum(p[k-1]*eps(k,r) for k in (1,2,3)) == 0
        lower = [E] + [-k for k in p]
        for i, j in product(range(4), repeat=2):
            eta = (1 if i == 0 else -1) * int(i == j)
            assert sum(eps(i,r)*eps(j,r) for r in (1,2,3)) == (
                -eta + lower[i]*lower[j]/(m*m)
            )
            if i*j == 0:
                continue
            assert sum(
                eps(i,r)*(E*eps(j,r)+p[j-1]*eps(0,r)) for r in (1,2,3)
            ) == E*int(i == j)
            for r in (1,2,3):
                kappa = p[i-1]*eps(j,r)-p[j-1]*eps(i,r)
                assert kappa == p[i-1]*int(j==r)-p[j-1]*int(i==r)
        count += 1
    print(f"Checked Proca modes, transverse projector and canonical brackets at {count} momenta.")


def check_one_particle():
    # Species labels 0 scalar, 1,2,3 vector. Take m=3, q=(4,0,0), i=1,j=2.
    # Remove the common point normalization 2(2 pi)^3 sqrt(m E_q).
    # Take c=1 and omit i in i[S,T]. The improvement contributes only
    # off-diagonal species blocks to T, hence only diagonal blocks to [S,C].
    m, q = 3, 4
    S_q = [[q if (i,j) in {(0,2),(2,0)} else 0 for j in range(4)] for i in range(4)]
    for t in range(-4,5):
        T = [[t+4*i+j for j in range(4)] for i in range(4)]
        T[0][0] = -m*q
        # S_0=0 kills the incoming term. No unrestricted entry of T changes this channel.
        kernel = sum(S_q[2][k]*T[k][0] for k in range(4))
        assert kernel == -m*q*q
    print(f"One-particle rotation defect at rest to q=(4,0,0) has normalized coefficient {kernel}.")


if __name__ == "__main__":
    check_superpotential()
    check_modes()
    check_one_particle()
