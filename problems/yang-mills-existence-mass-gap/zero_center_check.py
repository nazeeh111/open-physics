#!/usr/bin/env python3
"""Exact checks for center orbits and the curvature correction in SU(2)."""
from itertools import combinations, product

N = 3
sites = list(product(range(N), repeat=3))
axes = range(3)
links = list(product(sites, axes))
sectors = list(product(range(2), repeat=3))


def shift(x, i):
    return x[:i]+((x[i]+1) % N,)+x[i+1:]


def vertex(x, i):
    return tuple(x if k == i else 0 for k in axes)


def seam(s):
    return {(x, i) for x, i in links if x[i] == 0 and s[i]}


def magnetic_error(z):
    return sum(len(z & {(x, i), (shift(x, i), j), (x, j), (shift(x, j), i)}) % 2
               for x in sites for i, j in combinations(axes, 2))


def holonomy(z):
    return tuple(sum((vertex(k, i), i) in z for k in range(N)) % 2 for i in axes)


def character(chi, s):
    return (-1)**sum(x*y for x, y in zip(chi, s))


def main():
    counter = 0
    for e in links:
        # One central -I has trivial transport in the adjoint representation
        # but four negative plaquettes, so the original chord cost is nonzero.
        assert magnetic_error({e}) == 4
        counter += 1
    gauge = 0
    for s in sectors:
        for root in sites:
            transformed = seam(s) ^ {(x, i) for x, i in links
                                     if root in {x, shift(x, i)}}
            assert holonomy(transformed) == s
            assert magnetic_error(transformed) == 0
            gauge += 1
    checks = 0
    for chi, eta in product(sectors, repeat=2):
        assert sum(character(chi, s)*character(eta, s) for s in sectors) == (
            8 if chi == eta else 0)
        for s in sectors:
            target = holonomy(seam(s) ^ seam(eta))
            assert character(chi, target) == character(chi, s)*character(chi, eta)
            checks += 1
    print(counter, "central nonflat counterexamples")
    print(gauge, "central gauge-orbit tests")
    print(checks, "regular-character tests")


if __name__ == "__main__":
    main()
