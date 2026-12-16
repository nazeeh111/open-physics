#!/usr/bin/env python3
"""Exact common-frame, momentum and conditional tangent controls."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random

I = (Q(1), Q(0), Q(0), Q(0))
X = (Q(0), Q(1), Q(0), Q(0))
UNITS = tuple(tuple(Q(s*int(i == j)) for i in range(4))
              for s in (-1, 1) for j in range(4))
GROUP = UNITS + tuple(product((Q(-1, 2), Q(1, 2)), repeat=4))


def inv(x):
    a, b, c, d = x
    return (a, -b, -c, -d)


def mul(a, b):
    r, x, y, z = a
    s, u, v, w = b
    return (r*s-x*u-y*v-z*w, r*u+s*x+y*w-z*v,
            r*v+s*y+z*u-x*w, r*w+s*z+x*v-y*u)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def frame(x, g):
    return mul(mul(g[0], x), inv(g[1]))


def tests():
    rng = Random(31)
    counts = Counter()
    for _ in range(180):
        a, b, c, d = rng.choices(GROUP, k=4)
        previous = [a, b]
        advance = [c, d]
        current = [mul(a, c), mul(b, d)]
        left, right = rng.choices(GROUP, k=2)
        transport = frame(right, advance)
        va = mul(X, left)
        vb = mul(X, right)
        for u, v in ((left, right), (left, vb), (va, right), (va, vb)):
            raw = dot(u, frame(v, advance))
            moved = dot(frame(u, previous), frame(v, current))
            assert raw == moved
            counts['frame and tangent identities'] += 1
            counts['wrong advancement'] += raw != dot(frame(u, previous), frame(v, advance))
        assert mul(left, inv(transport))[0] == dot(left, transport)
    for n in (4, 8, 12):
        cube = [rng.choice(GROUP) for _ in range(n)]
        phi = [1j**k for k in range(n)]
        # Arbitrary termwise projection must commute with the sum.
        rows = [[float(dot(cube[i], cube[(i+j) % n])) for i in range(n)]
                for j in range(1, n)]
        total = [sum(row[i] for row in rows) for i in range(n)]
        for k in range(n):
            project = lambda row: sum(phi[i]*row[(i+k) % n] for i in range(n))
            assert sum(map(project, rows)) == project(total)
            counts['band projections'] += 1
    # For conditional tangent-score algebra choose nonproduct positive
    # rows with h whose joint mass times h has zero row and column sums.
    for _ in range(100):
        m = rng.randint(2, 6)
        n = rng.randint(2, 6)
        p = [[Q(rng.randint(1, 20)) for j in range(n)] for i in range(m)]
        x, y = rng.choices(GROUP, k=m), rng.choices(GROUP, k=n)
        a, b = rng.sample(range(m), 2)
        c, d = rng.sample(range(n), 2)
        h = [[Q((int(i == a)-int(i == b))*(int(j == c)-int(j == d)), p[i][j])
              for j in range(n)] for i in range(m)]
        raw = adjusted = 0
        for i in range(m):
            row = p[i]
            assert sum(v*w for v, w in zip(row, h[i])) == 0
            score = [dot(mul(X, x[i]), yy) for yy in y]
            center = sum(v*w for v, w in zip(row, score))/sum(row)
            for j in range(n):
                raw += row[j]*h[i][j]*(score[j]-center)
                adjusted += row[j]*h[i][j]*(score[j]-(y[j][0]-x[i][0]))
        assert raw == adjusted
        counts['additive cancellation'] += 1
        counts['wrong conditional sign'] += raw != 0
    print(sorted(counts.items()))


if __name__ == '__main__':
    tests()
