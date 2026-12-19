#!/usr/bin/env python3
"""Exact small finite-alphabet tests for the annular forms.

The tests use probability Haar on Z/2, mixtures of four distinct
product channels with full support, and a replicated-bit comparison.
All arithmetic uses integers and Fraction. No trajectory or mass is fitted.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod


def dot(mu, f, g):
    return sum(m*x*y for m, x, y in zip(mu, f, g))


def norm2(mu, f):
    return dot(mu, f, f)


def variance(mu, f):
    return norm2(mu, f) - sum(m*x for m, x in zip(mu, f))**2


def inspect(n, active, seed, independent=False):
    states = range(2**n)
    links = [1 << i for i in range(active)]
    latent = range(4)
    weights = [Q(1, 11), Q(2, 11), Q(3, 11), Q(5, 11)]
    q = [[Q(1, 2) if independent else
          Q(1+((i+2)*(z+1)+3*i*(seed+1)+z*seed) % 7, 8)
          for i in range(n)] for z in latent]
    laws = [[prod(p if x & (1 << i) else 1-p for i, p in enumerate(q[z]))
             for x in states] for z in latent]
    assert all(sum(mu) == 1 and min(mu) > 0 for mu in laws)
    mu = [sum(weights[z]*laws[z][x] for z in latent) for x in states]
    upper = max(2*max(p, 1-p) for row in q for p in row)
    lower = min(2*min(p, 1-p) for row in q for p in row)

    # All p_i and p_ij here are densities relative to probability Haar.
    def inv(p, i, x):
        return (p[x]+p[x ^ i])/(2*p[x])

    def inv_pair(i, j, x):
        return (mu[x]+mu[x ^ i]+mu[x ^ j]+mu[x ^ i ^ j])/(4*mu[x])

    def diff(g, i, x):
        return (g[x]-g[x ^ i])/2

    def mixed(g, i, j, x):
        return (g[x]-g[x ^ i]-g[x ^ j]+g[x ^ i ^ j])/4

    def generator(p, g):
        return [sum(diff(g, i, x)*inv(p, i, x) for i in links) for x in states]

    def heatbath(g):
        return [sum((g[x]-g[x ^ i])*mu[x ^ i]/(mu[x]+mu[x ^ i])
                    for i in links) for x in states]

    def first(f, g):
        return sum(mu[x]*inv(mu, i, x)*diff(f, i, x)*diff(g, i, x)
                   for i in links for x in states)

    g = [Q(((x+seed)*(3*x+1)+x.bit_count()) % 19 - 9) for x in states]
    lg = generator(mu, g)
    hz = [generator(nu, g) for nu in laws]
    for x in states:
        assert sum(weights[z]*laws[z][x]*hz[z][x] for z in latent) == mu[x]*lg[x]
    for z in latent:
        assert sum(a*b for a, b in zip(hz[z], laws[z])) == 0
    # Check the weighted cancellation with a flat maximal weight at
    # both outer links. A non-Haar mixture may have nonzero cross
    # terms between those two coordinates before weighting.
    terms = [[diff(g, i, x)*inv(mu, i, x) for x in states] for i in links]
    weights_root = [1 + abs(2*j + 1-active) for j in range(active)]
    weighted = [sum(w*w*t[x] for w, t in zip(weights_root, terms)) for x in states]
    root = [sum(w*t[x] for w, t in zip(weights_root, terms)) for x in states]
    total = sum((v-w)**2*dot(mu, f0, g0)
                for v, f0 in zip(weights_root, terms)
                for w, g0 in zip(weights_root, terms))
    assert weights_root[0] == weights_root[-1]
    assert 2*dot(mu, weighted, lg) == 2*norm2(mu, root) + total
    first_norm = first(g, g)
    assert first_norm == dot(mu, g, lg)
    assert dot(mu, g, heatbath(g)) <= upper*first_norm
    second = diagonal = correction = Q(0)
    for i in links:
        diagonal += sum(mu[x]*(inv(mu, i, x)*diff(g, i, x))**2 for x in states)
        for j in links:
            if i == j:
                continue
            centered = sum(mu[x]*inv_pair(i, j, x)*mixed(g, i, j, x)**2 for x in states)
            uncentered = sum(mu[x]*inv_pair(i, j, x)*diff(g, i, x)*diff(g, j, x)
                             for x in states)
            assert centered == uncentered
            second += centered
            correction += sum(mu[x]*(inv_pair(i, j, x)-inv(mu, i, x)*inv(mu, j, x))
                              *diff(g, i, x)*diff(g, j, x) for x in states)
    assert second + diagonal - correction == norm2(mu, lg)
    latent_diagonal = sum(
        weights[z]*sum(laws[z][x]*(inv(laws[z], i, x)*diff(g, i, x))**2
                       for x in states for i in links)
        for z in latent)
    latent_square = sum(weights[z]*norm2(laws[z], hz[z]) for z in latent)
    assert latent_square == second + latent_diagonal
    assert latent_square <= second + first_norm/lower
    if independent:
        assert first_norm + second == norm2(mu, lg)
        assert correction == 0
    for tau in [Q(1, 4), Q(1), Q(16)]:
        f = [y/tau+x for y, x in zip(g, lg)]
        charge = first(f, g)
        assert charge == dot(mu, f, lg)
        assert charge == first_norm/tau + norm2(mu, lg)
        assert dot(mu, weighted, g) >= 0
        boundary_drift = tau*dot(mu, weighted, lg)
        assert dot(mu, weighted, g) + boundary_drift == tau*dot(mu, weighted, f)
        weighted_f = [sum(w*w*diff(f, i, x)*inv(mu, i, x)
                          for w, i in zip(weights_root, links)) for x in states]
        assert dot(mu, weighted, g) + 2*boundary_drift <= tau*tau*dot(mu, weighted_f, f)
        hidden = sum(weights[z]*variance(laws[z], f) for z in latent)
        assert charge**2 <= hidden * latent_square
    return len(links)*(len(links)-1)


def replicated():
    # Given a fair sign, observe n different rows of n independent
    # signs with conditional bias b. The conditional variance of
    # their full average is exactly (1-b^2)/n^2.
    total = 0
    for n in range(1, 128):
        for b in [Q(1, 5), Q(1, 2), Q(3, 4)]:
            v = 1-b*b
            shell_var = v / n
            overall = shell_var / n
            assert n*n * overall == v
            assert n*n * overall <= sum(2*shell_var for _ in range(n))
            first_norm = Q(1, n*n)
            assert first_norm / (overall + b*b) <= 1/(n*n*b*b)
            total += 1
    print(f"Replicated-sign laws: {total} exact variance controls")


if __name__ == "__main__":
    count = pairs = 0
    for n, seed, frozen, haar in product(range(2, 6), range(4), (False, True), (False, True)):
        pairs += inspect(n, n-int(frozen), seed, haar)
        count += 1
    print(f"Finite forms: {count} weighted systems, {pairs} ordered mixed terms, {3*count} resolvents")
    replicated()
