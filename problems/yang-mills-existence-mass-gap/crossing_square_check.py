#!/usr/bin/env python3
"""Finite, rational checks of the endpoint bridge and short-square descent."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod


@lru_cache(None)
def K(t, x, y):
    # The two eigenvalues are 1 and 1/11, with top eigenvector (2,1).
    a = ((2, 1)[x]*(2, 1)[y])*F(1, 5)
    return a + (int(x == y)-a)*F(1, 11**t)


def W(t):
    return 1+F(1, 11**t)


def bridge(s, changed):
    # A,G0,B,G1 under an ordinary cycle or a nonstationary density tilt.
    assert s % 4 == 0
    r = s//4
    domain = [0, 1]
    pts = list(product(domain, repeat=4))
    G = list(product(domain, repeat=2))
    def joint(t):
        a, x, b, y = t
        return (K(r, a, x)*K(r, x, b)*K(r, b, y)*K(r, y, a)
                *(1+changed*(3*a+2*x+b*y+7*a*b*y)))
    norm = sum(map(joint, pts))
    q = {t: joint(t)/norm for t in pts}
    p0 = {(x, y): sum(z for (a, i, b, j), z in q.items() if x == i and y == j)
          for x, y in G}
    pa = {(x, y, a): sum(q[a, x, b, y] for b in domain)/p0[x, y]
          for x, y in G for a in domain}
    pb = {(x, y, b): sum(q[a, x, b, y] for a in domain)/p0[x, y]
          for x, y in G for b in domain}
    if changed == 0:
        assert pa == pb and norm == W(s)
    else:
        assert pa != pb
    ab = {(a, b): sum(p0[x, y]*pa[x, y, a]*pb[x, y, b] for x, y in G)
          for a, b in G}
    if changed == 0:
        for a, b in G:
            assert ab[a, b] == K(2*r, a, b)**2/W(s)
    margins = [{u: sum(z for p, z in ab.items() if p[i] == u)
                for u in domain} for i in (0, 1)]
    tests = 0
    for j in range(1, 5):
        n = 2*j
        block = {}
        old = {}
        for states in product(domain, repeat=n):
            bq = sum(p0[x, y]*prod((pa if i % 2 == 0 else pb)[x, y, v]
                                   for i, v in enumerate(states)) for x, y in G)
            qm = prod(margins[i % 2][v] for i, v in enumerate(states))
            kernels = [K(2*r, states[i-1], v) for i, v in enumerate(states)]
            base = prod(kernels)/W(s*j)
            old[states] = base
            block[states] = bq
            # Twice the logarithmic correction to TC at the endpoints.
            # The marginal terms can use each neighbor with half weight.
            correction = prod(margins[(i-1) % 2][states[i-1]]*margins[i % 2][v]
                              /kernels[i]**2 for i, v in enumerate(states))
            assert (bq/base)**2 == (bq/qm)**2 * correction*W(j*s)**2
            tests += 1
        assert sum(block.values()) == sum(old.values()) == 1
        for i in range(n):
            for a, b in G:
                x, y = (a, b) if i % 2 == 0 else (b, a)
                assert sum(z for v, z in block.items()
                           if v[i] == x and v[(i+1) % n] == y) == ab[a, b]
                tests += 1
    return tests


def renyi():
    tests = 0
    for m in range(2, 21, 2):
        for s in range(m, 28):
            def moment(width):
                total = F(0)
                for a, b in product(range(2), repeat=2):
                    p = K(s-width, a, b)/W(s)
                    q = K(m-width, a, b)/W(m)
                    total += K(width, a, b)*p*p/q
                return total
            bound = W(m)*W(2*s-m)/W(s)**2
            assert moment(m//2) == bound
            for u in range(m//2):
                assert moment(u) <= bound
                tests += 1
    return tests


def profile():
    tests = 0
    for j, k in product((3, 7, 9, 15), range(1, 36)):
        c = F(1, j)
        x = k*c
        f = lambda a, b: a+b-2*a*b
        g = lambda a: 1-2*a
        assert f(c, 2)-f(c, 1) == g(c)
        assert f(c, x)-x*g(c) == c
        for u in (F(0), c/13, c/2, c):
            assert f(x, u)+f(x, 2*c-u)-2*f(x, c) == 0
            tests += 1
    return tests


if __name__ == "__main__":
    print("bridge configurations and pair laws",
          sum(bridge(s, v) for s in (4, 8, 12) for v in (0, 1)))
    print("shorter arc comparisons", renyi())
    print("bilinear profile cancellations", profile())
