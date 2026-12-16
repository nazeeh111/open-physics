#!/usr/bin/env python3
"""Algebraic controls for Wilson pressure at sublinear observation precision.

Exact posterior examples use a noisy parity observation model and show why
a ratio moment of order k cannot simply be replaced by first moments. Exact
sphere tests use polynomial approximants, not the full exponential kernel.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod


def parity_evidence(twist, obs, truth, noise, penalty):
    defects = (sum(truth)+twist) % 2
    return penalty**defects*prod(noise if u != v else 1-noise for u, v in zip(obs, truth))


def posterior(tests):
    for n in (3, 4, 5):
        states = list(product((0, 1), repeat=n))
        for err in (Q(1, 6), Q(1, 3)):
            penalty = Q(1, 20)
            norm = (1+penalty)*2**(n-1)
            weights = [[], []]
            events = [[], []]
            for obs in states:
                for t in (0, 1):
                    row = [parity_evidence(t, obs, v, err, penalty) for v in states]
                    weights[t].append(sum(row)/norm)
                    # A prescribed candidate noise on a set of distinct edges.
                    events[t].append(sum(r for r, v in zip(row, states)
                                         if all(x != y for x, y in zip(obs, v)))/sum(row))
            p0, p1 = weights
            assert sum(p0) == sum(p1) == 1
            ratios = [y/x for x, y in zip(p0, p1)]
            assert sum(r*p for r, p in zip(ratios, p0)) == 1
            for t in (0, 1):
                assert sum(p*r**t*a for p, r, a in zip(p0, ratios, events[t])) == err**n
                tests['matched noise identities'] += 1
            for k in (2, 3, 4):
                assert sum(p*r**k for p, r in zip(p0, ratios)) > 1
                tests['failed first-moment product bounds'] += 1
            assert sum(p*a for p, a in zip(p0, events[1])) != err**n
            tests['missing change of measure'] += 1


def sphere_power(p, q):
    if p % 2 or q % 2:
        return Q(0)
    a, b = p//2, q//2
    return Q(prod(2*i+1 for i in range(a))*prod(2*i+1 for i in range(b)),
             2**(a+b)*factorial(a+b+1))


def convolve(a, b):
    # For z=u·v decompose v·w=z w_1 + sqrt(1-z^2) w_2.
    out = [Q(0)]*len(b)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            for r in range(0, j+1, 2):
                met = sphere_power(i+j-r, r)
                coeff = comb(j, r)*x*y*met
                for t in range(r//2+1):
                    out[j-r+2*t] += (-1)**t*comb(r//2, t)*coeff
    return out


def chains(tests):
    for beta in (Q(1, 4), Q(1, 2), Q(1)):
        for degree in (3, 5, 7):
            kernel = [beta**i/factorial(i) for i in range(degree+1)]
            mass = sum(c*sphere_power(i, 0) for i, c in enumerate(kernel))
            row = [c/mass for c in kernel]
            current = row
            for n in range(2, 10):
                current = convolve(current, row)
                assert sum(c*sphere_power(i, 0) for i, c in enumerate(current)) == 1
                positive = sum(current)
                negative = sum((-1)**i*c for i, c in enumerate(current))
                twice = sum(convolve(current, current))
                assert 0 < negative < 1 < twice < positive
                assert negative**2 < twice < positive**2
                tests['opposite twisted signs'] += 1
                tests['sphere normalizations'] += 1


def seam(tests):
    for shape in ((4, 4, 4), (6, 4, 8), (4, 6, 6)):
        m = prod(shape)//2
        data = Counter()
        for x, y, z in product(*map(range, shape)):
            if (y+z) % 2 == 0:
                data['free'] += 1
                # The two ends of a unit x-link on an even torus give -I.
                assert (-1)**(x+(x+1) % shape[0]) == -1
            for j in (1, 2):
                changed = ((y+1) % shape[1], z) if j == 1 else (y, (z+1) % shape[2])
                assert int((y+z) % 2 == 0)+int(sum(changed) % 2 == 0) == 1
                data['faces'] += 1
        assert data['free'] == m and data['faces'] == 4*m
        tests['seam signs'] += m
        tests['free spatial faces'] += data['faces']


def sphere_boundary(tests):
    # v(x)=x_1(3-|x|²) on the unit disk has zero normal derivative.
    for j in range(-25, 26):
        t = Q(j, 7)
        x, y = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        gx, gy = 2-2*x*x, -2*x*y
        assert gx*x+gy*y == 0
        nx, ny = -6*x*x-2*y*y, -4*x*y
        assert -(nx*gx+ny*gy) == gx*gx+gy*gy
        assert gx*gx+gy*gy > 0 or y == 0
        tests['Neumann signs'] += 1


if __name__ == '__main__':
    counts = Counter()
    for check in (posterior, chains, seam, sphere_boundary):
        check(counts)
    print(sorted(counts.items()))
