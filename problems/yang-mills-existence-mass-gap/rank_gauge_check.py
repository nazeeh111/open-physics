#!/usr/bin/env python3
"""Exact finite controls for nonadaptive Wilson marking tests.

Use a periodic binary center configuration on the spatial quotient and
a fourth-root-valued momentum character on the double cover. The phase,
decoder and distortion comparisons use exact integer arithmetic.
"""
from collections import Counter
from itertools import product
from random import Random


def main():
    rng = Random(20261214)
    tests = Counter()
    sides = (10, 7, 4)
    sites = tuple(product(*map(range, sides)))
    total = len(sites)
    tau = (5, 0, 0)

    def plus(x, y):
        return tuple((a+b) % n for a, b, n in zip(x, y, sides))

    def minus(x, y):
        return tuple((a-b) % n for a, b, n in zip(x, y, sides))

    def rep(x):
        return (x[0] % 5, x[1], x[2])

    def chi(x):
        return (-1 if x[0] % 2 else 1) * (1j**x[2])

    assert chi(tau) == -1
    quotient = tuple(x for x in sites if rep(x) == x)
    links = {(x, k): rng.choice((1, -1)) for x in quotient for k in (0, 1)}
    horizontal, vertical = (1, 0, 0), (0, 1, 0)

    def support(x):
        return frozenset(((rep(x), 0), (rep(plus(x, horizontal)), 1),
                          (rep(plus(x, vertical)), 0), (rep(x), 1)))

    assert len({support(x) for x in quotient}) == len(quotient)
    signs = {}
    for x in sites:
        signs[x] = 1
        for edge in support(x):
            signs[x] *= links[edge]
    translates = {r: tuple(signs[minus(x, r)] for x in sites) for r in quotient}
    original = translates[(0, 0, 0)]
    for r, row in translates.items():
        mismatch = sum(a != b for a, b in zip(row, original))
        if any(r):
            assert 4*mismatch >= total
            tests["nontrivial orbit distances"] += 1

    def decode(row):
        scores = {r: sum(a != b for a, b in zip(row, reference))
                  for r, reference in translates.items()}
        res = min(scores, key=scores.get)
        assert sum(s == scores[res] for s in scores.values()) == 1
        return res

    for k in (0, total//32, (total-1)//8):
        errors = set(rng.sample(range(total), k))
        for offset in sites[::7]:
            base = translates[rep(offset)]
            damaged = tuple(-a if i in errors else a for i, a in enumerate(base))
            r = decode(damaged)
            assert r == rep(offset)
            for sign in (1, -1):
                # A successful branch gives opposite signs at tau-related sites.
                recovered = sign if r == offset else -sign
                assert chi(r)*recovered == chi(offset)*sign
                assert chi(plus(r, tau))*(-recovered) == chi(offset)*sign
                tests["translated phase recoveries"] += 1
                if r != offset:
                    assert chi(r)*sign != chi(offset)*sign
                    tests["wrong representative sign"] += 1
    # One link change alters at most two positive squares and four mismatch
    # comparisons for any fixed translation.
    for edge in links:
        touched = {x for x in quotient if edge in support(x)}
        assert len(touched) == 2
        for r in quotient[::9]:
            union = touched | {rep(plus(x, r)) for x in touched}
            assert len(union) <= 4
            tests["bounded differences"] += 1
    print(sorted(tests.items()))


if __name__ == "__main__":
    main()
