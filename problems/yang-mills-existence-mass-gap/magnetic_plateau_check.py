#!/usr/bin/env python3
"""Exact controls for the finite estimates in magnetic-plateau.tex.

The cubical calculation uses integral elementary row operations. It
counts flat finite gauge fields on small tori with every Z/q coefficient
group, without integration at finite beta or any continuum extrapolation.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd
from random import Random


def contract():
    rng = Random(71902)
    cases = 0
    for size in range(1, 65):
        for _ in range(16):
            levels = [1 + F(rng.randrange(-25, 26), 10**7) for _ in range(size)]
            m1, m2, m4 = [sum(x**j - 1 for x in levels) for j in (1, 2, 4)]
            distance = max(abs(m2), abs(m4))
            assert sum((x**2-1)**2 for x in levels) == m4 - 2*m2
            assert (m1 - F(3, 4)*m2 + F(1, 8)*m4 ==
                    sum((x-1)**3 * (x+3)/8 for x in levels))
            assert distance <= F(1, 3072)
            assert abs(m1) <= F(15, 16)*distance
            cases += 1
    # A single second moment would not suffice, even exactly.
    x, y = F(1, 2), F(3, 2)
    assert (x**2 + y**2)/2 > ((x+y)/2)**2 == 1
    # Points on the circle of radius sqrt(2), approaching (1,1).
    for n in range(3, 101):
        x, y = F(n*n-2*n-1, n*n+1), F(n*n+2*n-1, n*n+1)
        assert min(x, y) > 0 and x*x + y*y == 2 and x + y < 2
    return cases


def integral_rank(shape):
    """Reduce the cochain equations with and without all six twist columns."""
    sites = list(product(*map(range, shape)))
    idx = {p: i for i, p in enumerate(sites)}
    volume = len(sites)
    links = 4*volume
    planes = list(combinations(range(4), 2))

    def move(p, i):
        return p[:i] + ((p[i]+1) % shape[i],) + p[i+1:]

    def reduce_columns(include_twists):
        pivots = {}
        for p in sites:
            for plane, (i, j) in enumerate(planes):
                row = {4*idx[p]+i: 1, 4*idx[move(p, i)]+j: 1,
                       4*idx[move(p, j)]+i: -1, 4*idx[p]+j: -1}
                if include_twists and p[i] == p[j] == 0:
                    row[links+plane] = 1
                while row:
                    key = min(row)
                    value = row[key]
                    if key not in pivots:
                        assert value in (-1, 1)
                        pivots[key] = {k: value*v for k, v in row.items()}
                        break
                    for k, v in pivots[key].items():
                        row[k] = row.get(k, 0) - value*v
                        if row[k] == 0:
                            del row[k]
        return len(pivots)

    flat = reduce_columns(False)
    with_twists = reduce_columns(True)
    assert links - flat == volume + 3
    assert with_twists == flat + 6
    return volume


def cyclic_orders():
    """Check the single-coordinate Galois and primary lift conditions."""
    roots, lifts, blocked = 0, 0, 0
    for q in range(2, 97):
        modulus = q*q
        squares = {v*v % modulus for v in range(modulus) if gcd(v, q) == 1}
        eligible = [1 + q*x in squares for x in range(q)]
        if q % 2 or q % 8 == 0:
            assert all(eligible)
        else:
            # This is a real obstruction to the independent multiplier proof.
            assert sum(eligible)*2 == q
            blocked += 1
        roots += len(eligible)
        for h in range(1, q+1):
            if q % h:
                continue
            k = q//h
            generator = k % q
            orbit = {(generator*(1+q*x)) % modulus for x in range(q)}
            assert len(orbit) == h
            # Among subgroups of Q projecting to the order h subgroup of A,
            # compare the smallest possible number of lifts of a generator.
            sizes = [modulus//step for step in range(1, modulus+1)
                     if modulus % step == 0 and q//gcd(step, q) == h]
            required = min(sizes)//h
            assert required >= h and ((required == h) == (gcd(h, k) == 1))
            lifts += 1
    return roots, lifts, blocked


def binary_orbits():
    """All physical indices, including signed permutations at b=(1,1,1)."""
    orbits = 0
    for b in product(range(2), repeat=3):
        for e in product(range(2), repeat=3):
            for m in product(*(range(x, 4, 2) for x in b)):
                orbit = {tuple((-x if i != a else x) % 4 for i, x in enumerate(m))
                         for a in range(3)} | {m}
                if all(b):
                    i, j = next((i, j) for i, j in combinations(range(3), 2)
                                if e[i] == e[j])
                    # Exchanging two spatial axes changes parity of signs.
                    swap = list(range(3))
                    swap[i], swap[j] = j, i
                    orbit |= {tuple((1 if swap[l] < swap[r] else -1)*x[swap[k]] % 4
                                    for k, (l, r) in enumerate(((1, 2), (0, 2), (0, 1))))
                              for x in orbit}
                assert len(orbit) == 2**sum(b)
                assert all((v[i] == m[i] if b[i] == 0 else v[i] % 2 == 1)
                           for v in orbit for i in range(3))
                orbits += 1
    return orbits


def complete_triangle():
    """Implement the subgroup propagation on the three free star coordinates."""
    cases = 0
    for h in range(1, 14):
        # Only the generating status matters in constructing new triangles.
        representatives = set(tuple(gcd(x, h) == 1 for x in triple)
                              for triple in product(range(h), repeat=3))
        for triangle in representatives:
            r = sum(triangle)
            if r == 3:
                continue
            accepted = []
            for v in product(range(h), repeat=3):
                links = tuple(gcd(x, h) == 1 for x in v)
                if max(triangle[k] + links[i] + links[j]
                       for k, (i, j) in enumerate(((1, 2), (0, 2), (0, 1)))) > r:
                    accepted.append(v)
            goal = h**3
            group = {(0, 0, 0)}
            for v in accepted:
                if v not in group:
                    group = {tuple((x+a*y) % h for x, y in zip(u, v))
                             for u in group for a in range(h)}
                if len(group) == goal:
                    break
            assert len(group) == goal
            cases += 1
    return cases


def exponential_accuracy():
    """Check the Fourier support argument on each possible leaf of a temporal star."""
    cases = 0
    for center in range(4):
        leaves = [v for v in range(4) if v != center]
        for size in (1, 2, 3):
            for subset in combinations(leaves, size):
                star = {tuple(sorted((center, v))) for v in subset}
                incident = {i: sum(i in e for e in star) for i in range(4)}
                if size <= 2:
                    assert min(incident.values()) == 0
                else:
                    for v in leaves:
                        assert incident[v] == 1
                cases += 1
    return cases


def main():
    print("finite contractions", contract())
    shapes = [(2, 2, 2, 2), (2, 2, 2, 4), (2, 3, 4, 5),
              (2, 4, 4, 4), (4, 4, 4, 4)]
    print("integral cochain volumes", [integral_rank(s) for s in shapes])
    print("unit products, lift counts, blocked moduli", cyclic_orders())
    print("binary orbits", binary_orbits())
    print("subgroup propagations", complete_triangle())
    print("star Fourier supports", exponential_accuracy())


if __name__ == "__main__":
    main()
