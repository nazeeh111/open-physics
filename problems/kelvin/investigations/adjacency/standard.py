"""An exact Delaunay realization of the forced component of contacts.py."""
from itertools import combinations, product
from contacts import Sphere, isomorphisms

D = [(0, 0, 0), (2, 2, 2)]
A = D + [p[k:] + p[:k] for p in [(0, 2, 1), (0, 2, 3)] for k in range(3)]
P = [tuple(x + 4*y for x, y in zip(a, v)) for a in A for v in product(range(-1, 2), repeat=3)]


def sq(p, q):
    return sum((x-y)**2 for x, y in zip(p, q))


def dot(p, q):
    return sum(x*y for x, y in zip(p, q))


def sub(p, q):
    return tuple(x-y for x, y in zip(p, q))


def det(a, b, c):
    return sum(a[k]*(b[k-2]*c[k-1] - b[k-1]*c[k-2]) for k in range(3))


def check_sphere(x, t, nearby):
    # Cramer's rule for twice the circumcentre relative to x.
    cols = list(zip(*(sub(a, x) for a in t)))
    rhs = tuple(sq(a, x) for a in t)
    d = det(*cols)
    assert d
    v = [det(*(cols[:j] + [rhs] + cols[j+1:])) for j in range(3)]
    if d < 0:
        v, d = [-u for u in v], -d
    assert dot(v, v) < 16*d*d
    for a in nearby:
        gap = sq(a, x)*d - dot(sub(a, x), v)
        assert gap == 0 if a in t else gap > 0
    return d


def check():
    vol, cells = 0, 0
    spheres = {n: Sphere(n) for n in (12, 14)}
    for x in A:
        nearby = [p for p in P if 0 < sq(x, p) < 16]
        neighbours = [p for p in nearby if sq(x, p) <= 6]
        n = len(neighbours)
        assert n == (12 if x in D else 14)
        graph = [{j for j, q in enumerate(neighbours) if 0 < sq(p, q) <= 6}
                 for p in neighbours]
        phi = next(isomorphisms(graph, spheres[n].N))
        if n == 14:
            slots = sorted(phi[i] for i, p in enumerate(neighbours)
                           if tuple(a % 4 for a in p) in D)
            assert len(slots) == 4 and slots[-1] < 12
            assert all(b-a == 3 for a, b in zip(slots, slots[1:]))
        for t in combinations(neighbours, 3):
            if all(sq(a, b) <= 6 for a, b in combinations(t, 2)):
                vol += check_sphere(x, t, nearby)
                cells += 1
    assert vol == 24 * 4**3 and cells == 4 * 46
    print("A15 reference has 46 empty-sphere tetrahedra and volume 64 per cube of side four")


if __name__ == "__main__":
    check()
