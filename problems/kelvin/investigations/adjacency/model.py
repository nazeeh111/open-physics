"""Independent tetrahedral construction check for all local slab transitions."""

from collections import Counter
from itertools import combinations, product

from barrels import H, L, N, V, pair, template

O = (0, 0, 0)
U, W = (1, 0), (0, 1)


def add(p, q):
    return p[0] + q[0], p[1] + q[1]


def sub(p, q):
    return p[0] - q[0], p[1] - q[1]


def transform(bit, u, v):
    return (v if bit else u), add(u, v)


def inverse(bit, u, v):
    return (sub(v, u), u) if bit else (u, sub(v, u))


def slab(z, u, v):
    """A patch between z and z+1. Keep only tetrahedra containing O."""
    for x, y in product(range(-5, 6), repeat=2):
        if (x % 2 != z % 2) or (y % 2 != z % 2):
            continue

        def point(i, j, k):
            return (i*u[0] + j*v[0], i*u[1] + j*v[1], k)

        def make(face):
            if O in face:
                yield frozenset(face)

        a = point(x, y, z)
        b = point(x+2, y, z)
        c = point(x, y+2, z)
        d = point(x+2, y+2, z)
        e = point(x+1, y+1, z+1)
        f = point(x-1, y+1, z+1)
        g = point(x+1, y-1, z+1)
        h = point(x-1, y-1, z+1)
        yield from make((a, b, c, e))
        yield from make((d, b, c, e))
        yield from make((h, e, f, a))
        yield from make((h, e, g, a))
        yield from make((a, b, e, g))
        yield from make((a, c, e, f))


def star(a, u=U, v=W):
    # Only the incoming bit is needed. The slab above uses u, v.
    left = inverse(a, u, v)
    return set(slab(-1, *left)) | set(slab(0, u, v))


def edge_degrees(tets):
    return Counter(x for t in tets for x in t if x != O)


def test():
    labels = [(*L[i], H[i]) for i in V]
    wanted = {frozenset([O, labels[i], labels[j], labels[k]])
              for i, j, k in combinations(V, 3)
              if j in N[i] and k in N[i] & N[j]}
    assert len(wanted) == 24
    for p, a, b in product((0, 1), repeat=3):
        tets = star(a)
        assert wanted == tets
        assert edge_degrees(tets) == {labels[i]: len(N[i]) for i in V}
        stars = {-1: star(p, *inverse(a, U, W)), 0: tets,
                 1: star(b, *transform(b, U, W))}
        marked = set()
        for i in V:
            source = labels[i]
            degrees = edge_degrees(stars[H[i]])
            for j in N[i]:
                delta = tuple(s - t for s, t in zip(labels[j], source))
                assert degrees[delta] in (5, 6)
                if degrees[delta] == 6:
                    marked.add(pair(i, j))
            incident = {frozenset(tuple(s - t for s, t in zip(point, source))
                                  for point in tet)
                        for tet in tets if source in tet}
            assert incident <= stars[H[i]]
        assert marked == set(template(a, b))
    print("8 three-bit windows recover all 24 tetrahedra, all markings and adjacent stars")


if __name__ == "__main__":
    test()
