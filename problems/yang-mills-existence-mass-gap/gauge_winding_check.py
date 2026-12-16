#!/usr/bin/env python3
"""Exact controls on center cocycles, transfer convexity and pressure loss."""
from collections import Counter
from fractions import Fraction
from itertools import product


def cocycles(H, modulus, stats):
    # Two spatial winding circles and an intervening open interval.
    vertices = tuple(product(range(H), range(2)))
    links = [((i, t), ((i+1) % H, t), int(i+1 == H)) for i, t in vertices]
    links += [((i, 0), (i, 1), 0) for i in range(H)]
    for mask in range(1 << len(links)):
        adj = {v: [] for v in vertices}
        for j, (x, y, wrap) in enumerate(links):
            if mask >> j & 1:
                adj[x].append((y, wrap))
                adj[y].append((x, -wrap))
        val = {}
        jumps = []
        for v in vertices:
            if v in val:
                continue
            val[v] = 0
            stack = [v]
            while stack:
                x = stack.pop()
                for y, a in adj[x]:
                    if y in val:
                        jumps.append(val[x]+a-val[y])
                    else:
                        val[y] = val[x]+a
                        stack.append(y)
        winding = any(jumps)
        exact = all(t % modulus == 0 for t in jumps)
        if not winding:
            assert exact
            for j, (x, y, wrap) in enumerate(links):
                if mask >> j & 1:
                    assert (val[y]-val[x]-wrap) % modulus == 0
            stats["unwound exact patterns"] += 1
            if any(mask >> j & 1 and e[2] for j, e in enumerate(links)):
                stats["unwound across seam"] += 1
        else:
            assert bin(mask).count("1") >= H
            stats["winding patterns"] += 1
            if not exact:
                stats["obstructed periods"] += 1


def lag_convexity(stats):
    eigs = (Fraction(1), Fraction(4, 5), Fraction(1, 3), Fraction(0))
    for n in range(4, 20, 2):
        for a, b in product(eigs, repeat=2):
            vals = [a**k*b**(n-k) for k in range(n+1)]
            assert all(vals[i-1]+vals[i+1] >= 2*vals[i] for i in range(1, n))
            assert all(y >= vals[0]+i*(vals[1]-vals[0]) for i, y in enumerate(vals))
            stats["lag comparisons"] += 1
    for t in range(1, 15):
        r = Fraction(t, t+1)
        q = r*r/((1-r)*(2-r))
        for sz, g in product(range(1, 9), (0, 1, 3)):
            F = g+r*sz
            D = (1-r)*sz
            assert (F-g)**2 == q*D*(F-g+2*D)
            assert F == r*(F+D)+(1-r)*g
            stats["shifted pressures"] += 1


if __name__ == "__main__":
    bag = Counter()
    for modulus in (2, 3, 4):
        cocycles(4, modulus, bag)
    lag_convexity(bag)
    print(sorted(bag.items()))
