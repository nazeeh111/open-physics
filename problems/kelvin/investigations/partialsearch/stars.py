"""Exact volumes for the disjoint corners used in the vertex experiment."""

import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import certify as cert

c = cert.c
CLASSES = {(4, 5, 5, 5, 6, 6): "A", (5, 5, 5, 6, 6, 6): "B", (4, 4, 6, 6, 6, 6): "C"}


def group(points):
    distances = []
    for x, y in combinations(points, 2):
        a = c.sub(x, y)
        distances.append(c.dot(a, a))
    return CLASSES[tuple(sorted(distances))]


def vertex(z, endpoint):
    # Fix a lift of the first site in the four-point set.
    V = sorted(tuple(s + a for s, a in zip(z[0], r)) for r in z[endpoint + 1])
    u = tuple(4 * (v // 4) for v in V[0])
    return tuple(c.sub(v, u) for v in V)


def orbits():
    groups = {g: set() for g in "ABC"}
    sectors = Counter()
    edges = set()
    for z in c.skeleton():
        v = vertex(z, 1)
        g = group(v)
        groups[g].add(v)
        sectors[v] += 1
        if z[0] == c.O[0]:
            edges.add(z[1])
    assert set(sectors.values()) == {12}
    assert len(edges) == 12
    e = next(iter(edges))
    assert {c.ortho(h, e) for h in c.GROUP if h[2][0] == 0} == edges
    for z in c.skeleton():
        orbit = {vertex(c.move(h, z), 1 if c.sign(*h[:2]) > 0 else 2) for h in c.GROUP}
        assert orbit == groups[group(vertex(z, 1))]
    return {g: len(v) for g, v in groups.items()}


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    counts = orbits()
    assert counts == {"A": 24, "B": 16, "C": 6}
    print("Vertex counts", counts)
    p, n, q, entries = c.build(cert.GRADE)
    assert p == n == 6
    pockets = Counter()
    host = Counter()
    units = Counter()
    for z, m, controls in entries:
        sides = (12 if z[0] in c.O[:2] else 14, 14)
        assert c.reverse(z)[0] not in c.O[:2]
        for part in c.split(p, n):
            corners = [a for a in (1, 2) if min(k[a] for k in part) >= 18]
            if not corners:
                continue
            assert len(corners) == 1 and (34, 1, 1) not in part
            a = corners[0]
            g = group(z[1 + a])
            X, J = c.geom(p, [controls[k] for k in part])
            both = m * c.integrate(10, c.combine(zip(z[1], J))) / (6 * q * q)
            first = m * c.integrate(16, c.pair(X, J)) / (3 * q**3)
            assert 0 < first < both
            units[g] += m
            pockets[g] += both
            host[sides[0]] += first
            host[sides[1]] += both - first
    assert sum(pockets.values()) == sum(host.values())
    assert all(units[g] == 12 * counts[g] * 9 for g in counts)
    fresh = [pockets[g] / counts[g] for g in "ABC"]
    removed = [host[12] / 2, host[14] / 6]

    def ceilings(rows):
        return [-((-v) * 10**9 // 1) for v in rows]

    print("Per-vertex volume ceilings x 10^9 for A, B, C", *ceilings(fresh))
    print("Per-host fraction ceilings x 10^9 for 12, 14", *ceilings(removed))
    r, cap, target = F(".79"), F(".092"), F(".050")
    assert max(fresh) < cap and max(removed) < 1 - r**3
    s, bound, D, d = F("5.288339") / 2, F(".6151"), F("2.87"), F("2.667")
    cost = max(D, d + s / (r * (1 + r + r * r))) + target / r
    assert (1 - bound) ** 3 * 36 * F("3.14159") > cap * cost**3
    print("All scales, vertex-confined gain per fresh volume at least", target)


if __name__ == "__main__":
    main()
