"""Rational controls for splitting, finite flux counts and the physical transfer."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import gcd, prod
from random import Random


def splitting():
    rng = Random(591286)
    cases = corrected = 0
    for m, power, _ in product(range(1, 10), (4, 6, 8, 12, 25), range(8)):
        levels = [1 + Q(rng.randint(-4, 4), 10**power) for i in range(m)]
        g = {r: sum(v**r-1 for v in levels) for r in (1, 2, 4)}
        cost = max(abs(v) for v in g.values())
        sq = sum((v*v-1)**2 for v in levels)
        excess = g[1] - 3*g[2]/4 + g[4]/8
        assert sq == g[4]-2*g[2] <= 3*cost
        assert excess == sum((v-1)**3*(v+3) for v in levels)/8
        # A fully rational version of the nonlinear remainder.
        assert excess**2 <= (3*cost)**3
        assert abs(g[1]) <= 15*cost/16
        corrected += int(excess != 0)
        # Rectangles stay in the chosen class by doubling the shortest.
        for d in (1, 2, 4):
            sides = [1]+[Q(rng.randint(10, 40), 10) for i in range(3)]
            sides[0] *= d
            assert max(sides) <= 4*min(sides)
        cases += 1
    assert corrected > 250
    return cases, corrected


def moments():
    rng = Random(1938)
    cases = dropped = 0
    for n, g, t, w in product((4, 6, 8), (1, 2, 3), (1, 3, 5), (0, 1, 4)):
        length = 32
        x = [Q(1)]*g+[Q(rng.randint(1, 8), 10) for i in range(n-g)]
        b = [[rng.randint(-12, 12) for i in range(n)] for j in range(n)]
        gram = [[sum(r[i]*r[j] for r in b) for j in range(n)] for i in range(n)]
        # Contributions as unnormalized traces. Every index of the first
        # sum has long arc in the post-g tail.
        tail = sum(x[i]**(length-2*w-t)*x[j]**t*b[j][i]**2
                   for i in range(g, n) for j in range(n))
        fourth = sum(x[i]**(length-4*w)*sum(v*v for v in gram[i]) for i in range(n))
        heat = sum(y**(length-2*t) for y in x[g:])
        assert tail**2 <= fourth*heat
        dropped += int(tail**2 > fourth*sum(y**(length+2*t) for y in x[g:]))
        cases += 1
    # Deterministically detect changing the lag sign with an insertion
    # carrying a high-energy input straight into the ground vector.
    for t in range(1, 11):
        x = Q(1, 2)
        exact = x**(32-t)
        assert exact**2 == x**32*x**(32-2*t)
        assert exact**2 > x**32*x**(32+2*t)
        dropped += 1
    return cases, dropped


def unit_rank(rows):
    """Compute rank by integral row/column operations, verifying unit pivots."""
    r = 0
    while rows:
        choices = [(i, j) for i, row in enumerate(rows)
                   for j, b in enumerate(row) if abs(b) == 1]
        if not choices:
            assert not any(any(row) for row in rows)
            break
        i, j = choices[0]
        line = rows.pop(i)
        for row in rows:
            scale = line[j]*row[j]
            if scale:
                row[:] = [u-scale*v for u, v in zip(row, line)]
            assert row[j] == 0
        r += 1
    return r


def flat_flux():
    shapes = 0
    for lens in ((2, 2, 2, 2), (2, 2, 2, 4)):
        pts = list(product(*(range(s) for s in lens)))
        index = {p: 4*i for i, p in enumerate(pts)}
        def move(p, j):
            q = list(p)
            q[j] = (q[j]+1) % lens[j]
            return tuple(q)
        v = prod(lens)
        rows = []
        for p in pts:
            for k, (i, j) in enumerate(combinations(range(4), 2)):
                line = [0]*(4*v+6)
                line[index[p]+i] += 1
                line[index[move(p, i)]+j] += 1
                line[index[move(p, j)]+i] -= 1
                line[index[p]+j] -= 1
                line[4*v+k] = int(p[i] == p[j] == 0)
                rows.append(line)
        assert unit_rank([line[:4*v] for line in rows]) == 3*v-3
        assert unit_rank(rows) == 3*v+3
        shapes += 1
    cases = 0
    for q in range(2, 248):
        if q != 2 and q % 2 == 0 and q % 8:
            continue
        divisors = [d for d in range(1, q+1) if q % d == 0 and gcd(d, q//d) == 1]
        for d, h in product(divisors, divisors):
            k = q//h
            factor = Q(d**3, (q//d)**3)
            joint = d*d*k*k//gcd(d*d, k*k)
            count = (q*q//joint)**6
            value = factor*count*Q(q**3, h**6)
            assert value == (h*d//gcd(h, d)**2)**6
            assert (value == 1) == (d == h)
            cases += 1
    return shapes, cases


if __name__ == "__main__":
    print("Split identities and nonzero corrections", splitting())
    print("Fourth-moment tails and reversed-lag failures", moments())
    print("Integral flatness ranks and divisor ratios", flat_flux())
