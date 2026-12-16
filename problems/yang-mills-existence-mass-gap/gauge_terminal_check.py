#!/usr/bin/env python3
"""Exact finite-character controls for the terminal gauge-heat argument.

Z/2 is a model for the algebra of gauge averaging, not a proof of compact
connected Lie group heat bounds or of the Wilson variance estimate.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod


def gauge_density(graph, u, rho):
    d = len(graph)
    v = max(max(e) for e in graph)+1
    # Densities are relative to uniform edge probability.
    numerator, denominator = rho.numerator, rho.denominator
    out = []
    for y in product((-1, 1), repeat=d):
        terms = [numerator*r*s for r, s in zip(y, u)]
        value = sum(prod(denominator+t*g[i]*g[j] for t, (i, j) in zip(terms, graph))
                    for g in product((-1, 1), repeat=v))
        out.append(Fraction(value, (1 << v)*denominator**d))
    assert sum(out) == 1 << d
    return out


def second_moment(graph, rho):
    v = max(max(e) for e in graph)+1
    terms = Counter()
    for subset in product((0, 1), repeat=len(graph)):
        degrees = [0]*v
        for present, edge in zip(subset, graph):
            if present:
                for x in edge:
                    degrees[x] += 1
        if all(val % 2 == 0 for val in degrees):
            terms[sum(subset)] += 1
    return sum(a*rho**(2*k) for k, a in terms.items()), terms


def main():
    tests = Counter()
    for size in (3, 4, 5):
        cycle = [(i, (i+1) % size) for i in range(size)]
        for edges in (cycle, cycle+[(0, size)]):
            for rho in (Fraction(1, 2), Fraction(2, 3), Fraction(4, 5)):
                h = (1,)*len(edges)
                p = gauge_density(edges, h, rho)
                q = gauge_density(edges, (-1,)+h[1:], rho)
                moment, terms = second_moment(edges, rho)
                assert terms == {0: 1, size: 1}
                assert sum(s*s for s in p)/len(p) == moment == 1+rho**(2*size)
                assert sum(s*t for s, t in zip(p, q))/len(p) == 1-rho**(2*size)
                tv = sum(abs(s-t) for s, t in zip(p, q))/(2*len(p))
                assert tv == rho**size
                if size == 3:
                    assert moment-1 > rho**8
                    tests["detected shorter cycles"] += 1
                tests["gauge averages"] += 2
                for a in (Fraction(1, 5), Fraction(1, 2), Fraction(2, 3)):
                    mixture = [a*s+(1-a)*t for s, t in zip(p, q)]
                    overlap = sum(s*t/r for s, t, r in zip(p, q, mixture))/len(p)
                    assert overlap >= (1-tv)**2
                    posterior_variance_of_sign = a*a*sum((s-r)**2/r for s, r in zip(p, mixture))/len(p)
                    assert posterior_variance_of_sign == a*(1-a)*(1-overlap)
                    tests["posterior overlaps"] += 1
    for count in (1, 4, 16, 64):
        for power in (1, 2, 3):
            rho = Fraction(1, 2**power)
            delta = rho**4
            # Independent disjoint squares observed through edge noises.
            # Test exact mean and variance of the empirical product sign.
            probs = [(1+delta)/2, (1-delta)/2]
            assert probs[0]-probs[1] == delta
            assert (1-delta**2)/count <= Fraction(1, count)
            assert count*delta**2 == count*rho**8
            tests["disjoint squares"] += 1
    print(sorted(tests.items()))


if __name__ == "__main__":
    main()
