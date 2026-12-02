"""Exact checks for the period-three cell and the partial gauge action at a corner."""
from itertools import combinations, permutations, product
from collections import Counter
from random import Random

axes = range(4)
pairs = list(combinations(axes, 2))
vertices = list(product(range(3), repeat=4))


def shift(x, i):
    return tuple((v + (k == i)) % 3 for k, v in enumerate(x))


def boundary(x, i, j):
    return [(x, i, 1), (shift(x, i), j, 1),
            (shift(x, j), i, -1), (x, j, -1)]


def active(x, ij):
    return all(x[k] == [p for p in pairs if k not in p].index(ij)
               for k in axes if k not in ij)


owners = {}
for ij in pairs:
    sheet = [x for x in vertices if active(x, ij)]
    assert len(sheet) == 9
    divergence = Counter()
    for x in sheet:
        for v, k, sign in boundary(x, *ij):
            assert owners.setdefault((v, k), ij) == ij
            divergence[v, k] += sign
    assert all(net == 0 for net in divergence.values())
print("Each of six orientations has 9 faces, zero boundary, disjoint edge ownership.")

# Noncommuting group check. S3 supplies finite exact link arithmetic.
group = list(permutations(range(3)))
identity = group[0]


def mul(a, b):
    return tuple(a[k] for k in b)


def inv(a):
    return tuple(a.index(k) for k in range(3))


def hol(links, path):
    value = identity
    for v, k, sign in path:
        g = links[v, k]
        value = mul(value, g if sign == 1 else inv(g))
    return value


rng = Random(20261202)
links = {(x, k): rng.choice(group) for x in vertices for k in axes}
origin = vertices[0]
affected = set()
for x in vertices:
    for i, j in pairs:
        if i < 2 <= j and any(k < 2 and (v == origin or shift(v, k) == origin)
                               for v, k, _ in boundary(x, i, j)):
            affected.add((x, i, j))
assert len(affected) == 16
loop = boundary(origin, 0, 3)
seen = set()
for h in group:
    acted = links.copy()
    for (v, k), g in links.items():
        if k < 2 and v == origin:
            acted[v, k] = mul(h, g)
        elif k < 2 and shift(v, k) == origin:
            acted[v, k] = mul(g, inv(h))
    assert hol(acted, loop) == mul(h, hol(links, loop))
    seen.add(hol(acted, loop))
    for x in vertices:
        for i, j in pairs:
            if (x, i, j) in affected:
                continue
            a = hol(links, boundary(x, i, j))
            b = hol(acted, boundary(x, i, j))
            assert sum(u == v for u, v in enumerate(a)) == sum(u == v for u, v in enumerate(b))
assert seen == set(group)
print("All 6 corner actions cover S3; 16 mixed faces can change; other characters agree.")

# Audit the triangular torus change of variables by actual incidence.
def check_pivots(side):
    sites = sorted(product(range(side), repeat=4), key=sum)
    assigned = {(x, i) for x in sites for i in axes
                if x[i] < side - 1 and not any(x[:i])}
    volume = side ** 4
    assert len(assigned) == volume - 1
    faces = set()

    def introduce(x, i, j):
        y = tuple(v - (k == j) for k, v in enumerate(x))
        z = tuple((v + (k == i)) % side for k, v in enumerate(y))
        face = (y, tuple(sorted((i, j))))
        other_edges = {(y, i), (y, j), (z, j)}
        assert (x, i) not in assigned and other_edges <= assigned
        assert face not in faces
        faces.add(face)
        assigned.add((x, i))

    for x in sites:
        for i in axes:
            if x[i] != side - 1 and (x, i) not in assigned:
                introduce(x, i, next(j for j in range(i) if x[j]))
    for i in axes:
        root = tuple(side - 1 if k == i else 0 for k in axes)
        assigned.add((root, i))
        for x in sites:
            if x[i] == side - 1 and x != root:
                introduce(x, i, next(j for j in axes if j != i and x[j]))
    assert len(assigned) == 4 * volume and len(faces) == 3 * volume - 3
    return len(faces)


for side in (3, 4, 5, 6):
    print(f"Side {side}: {check_pivots(side)} independent face pivots.")
