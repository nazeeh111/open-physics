#!/usr/bin/env python3
"""Exact checks of the tree gauge, surviving modes and power estimates.

The cubical ranks are over F_2 and the explicit velocity example is an
abelian infinitesimal test. Neither is a Wilson continuum extrapolation.
"""
from collections import Counter
from itertools import product
from math import prod


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            k = row.bit_length()-1
            if k not in pivots:
                pivots[k] = row
                break
            row ^= pivots[k]
    return len(pivots)


def test_box(partitions, tests):
    sides = tuple(map(sum, partitions))
    sites = tuple(product(*(range(n) for n in sides)))
    starts = tuple({sum(axis[:j]) for j in range(len(axis))} for axis in partitions)
    ends = tuple({(a-1) % n for a in begin} for n, begin in zip(sides, starts))
    lookup = {}
    anchors = [[] for _ in sides]
    counts = Counter()

    def shift(x, k):
        return tuple((u+(j == k)) % n for j, (u, n) in enumerate(zip(x, sides)))

    for x in sites:
        for j in range(4):
            tree = x[j] not in ends[j] and all(x[i] in starts[i] for i in range(j))
            if tree:
                lookup[x, j] = 0
                counts[shift(x, j)] += 1
                continue
            lookup[x, j] = 1 << tests['active']
            tests['active'] += 1
            if x[j] in ends[j] and all(x[i] in starts[i] for i in range(4) if i != j):
                anchors[j].append(lookup[x, j])
    n = len(sites)
    boxes = prod(map(len, partitions))
    assert all(counts[x] == int(any(x[j] not in starts[j] for j in range(4))) for x in sites)
    assert all(len(edges) == boxes for edges in anchors)
    assert tests['active'] == 3*n+boxes
    tests['tree vertices'] += n
    tests['coarse paths'] += 4*boxes
    del tests['active']
    faces = []
    for x in sites:
        for i in range(4):
            for j in range(i+1, 4):
                faces.append(lookup[x, i] ^ lookup[shift(x, i), j] ^
                             lookup[shift(x, j), i] ^ lookup[x, j])
    assert rank(faces) == 3*n-3
    assert rank(faces+sum(anchors, [])) == 3*n+boxes
    tests['full ranks'] += 1
    for k in range(4):
        # Without an entire anchor direction the flat winding is invisible.
        missing = sum(anchors[:k]+anchors[k+1:], [])
        assert rank(faces+missing) < 3*n+boxes
        tests['winding controls'] += 1


def concentration(q, tests):
    # In one unfurled q-box let f=z*(-1)^t. Remove its tree gradient
    # components and compute exact link/curl energies on internal cells.
    # These velocities show why q^4 and q^3 cannot be lowered for the
    # internal- and side-link square sums with this coordinate tree.
    p = range(q)
    values = {}
    for v in product(p, repeat=4):
        for j in range(4):
            if v[j]+1 == q:
                continue
            _, _, z, t = v
            tree = all(a == 0 for a in v[:j])
            val = (0, 0, (-1)**t, -2*z*(-1)**t)[j]
            values[v, j] = 0 if tree else val
    link = sum(u*u for u in values.values())
    side = sum(u*u for (v, j), u in values.items() if v[0] == 0 and j != 0)
    energy = 0
    for v in product(p, repeat=4):
        for i in range(4):
            for j in range(i+1, 4):
                if max(v[i], v[j])+1 == q:
                    continue
                vi = tuple(x+int(k == i) for k, x in enumerate(v))
                vj = tuple(x+int(k == j) for k, x in enumerate(v))
                energy += (values[v, i]+values[vi, j]-values[vj, i]-values[v, j])**2
    assert energy == 4*(q-1)**2+2*q*(q-1)
    assert 20*link >= q**4*energy
    assert 20*side >= q**3*energy
    tests['velocity lower tests'] += 2


def periodic_concentration(q, tests):
    # The periodic change of velocity is the gradient except for the
    # removed internal z edges. Its curl equals minus the curl removed.
    def removed(x, y, z, t):
        return int(x % q == y % q == 0 and z % q < q-1)*(-1)**(t % q)
    energy = 0
    for v in product(range(q), repeat=4):
        for k in (0, 1, 3):
            w = tuple(a+int(i == k) for i, a in enumerate(v))
            energy += (removed(*w)-removed(*v))**2
    assert energy == 8*q*(q-1)
    tests['periodic sharpness'] += 1


if __name__ == '__main__':
    data = Counter()
    for partitions in (((2, 2),)*4, ((2, 3),)*4,
                       ((3, 2), (2, 2), (3, 3), (2, 3))):
        test_box(partitions, data)
    for size in range(2, 9):
        concentration(size, data)
    for size in (2, 4, 6, 8):
        periodic_concentration(size, data)
    print(sorted(data.items()))
