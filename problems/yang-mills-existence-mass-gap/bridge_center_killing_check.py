#!/usr/bin/env python3
"""Exact transfer powers with first and repeated bad-slice events."""
from fractions import Fraction as Q


def mm(a, b):
    return [[sum(x*y for x, y in zip(r, c)) for c in zip(*b)] for r in a]


def run():
    cases = 0
    failure = 0
    for nstates in [2, 4, 6]:
        for q in [Q(1, 4), Q(2, 5), Q(5, 7)]:
            for nbad in range(1, nstates):
                k = [[(q if i == j else 0) + (1-q)/nstates
                      for j in range(nstates)] for i in range(nstates)]
                p = [row[:nbad] for row in k[:nbad]]
                a = k
                b = p
                top = q+(1-q)*nbad/nstates
                for n in range(1, 9):
                    tr = sum(a[i][i] for i in range(nstates))
                    miss = sum(b[i][i] for i in range(nbad))
                    assert tr == 1+(nstates-1)*q**n
                    assert miss == top**n+(nbad-1)*q**n
                    one = sum(a[i][i] for i in range(nbad))
                    assert one/tr == Q(nbad, nstates)
                    if n >= 4:
                        assert top**n <= miss <= nbad*top**n
                        assert miss/tr >= top**n/nstates
                        if miss/tr < top**n:
                            failure += 1
                        cases += 1
                    a = mm(a, k)
                    b = mm(b, p)
    assert cases and failure
    scalings = 0
    for u in range(2, 23):
        # a=u^(-8), H >= u^9, ell=u^3, M/(beta D)=u^(-6).
        a, ell = Q(1, u**8), u**3
        for h in (u**9, u**9+1, u**15):
            assert ell <= h*Q(1, u**6)
            assert ell**8 * a**3 == 1
            assert ell*Q(1, u**9) == Q(1, u**6)
            scalings += 1
    print("Exact repeated-miss powers, failures to drop trace denominator, scales:",
          cases, failure, scalings)


if __name__ == "__main__":
    run()
