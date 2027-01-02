"""Certify the direction incidences in fixed-affine.md by integer arithmetic."""

from collections import Counter, defaultdict
from itertools import combinations
from math import gcd


POINTS = [
    (14, -184, 25), (53, -32, -179), (29, 63, -149), (-52, 179, 123),
    (22, 123, -50), (-32, -180, -91), (60, 11, 71), (-91, -56, 89),
]


def difference(a, b):
    return tuple(u - v for u, v in zip(a, b))


def normal(a, b):
    """Primitive integer cross product with first nonzero coordinate positive."""
    x, y, z = a
    u, v, w = b
    vector = y*w - z*v, z*u - x*w, x*v - y*u
    divisor = gcd(*vector)
    assert divisor, "coincident lines or planes, or collinear vertices"
    if next(entry for entry in vector if entry) < 0:
        divisor = -divisor
    return tuple(entry // divisor for entry in vector)


def check(n, max_shared, expected_count, expected_groups):
    triangles = {}
    for triple in combinations(range(n), 3):
        a, b, c = (POINTS[i] for i in triple)
        triangles[triple] = normal(difference(b, a), difference(c, a))

    lines = {}
    for t, u in combinations(triangles, 2):
        if len(set(t) & set(u)) <= max_shared:
            lines[t, u] = normal(triangles[t], triangles[u])
    assert len(lines) == len(set(lines.values())) == expected_count

    groups = defaultdict(set)
    for a, b in combinations(lines, 2):
        groups[normal(lines[a], lines[b])].update((a, b))
    assert sum(len(g)*(len(g)-1) for g in groups.values()) == len(lines)*(len(lines)-1)
    sizes = Counter()
    for group in groups.values():
        if len(group) > 2:
            common = set.intersection(*(set(pair) for pair in group))
            assert len(common) == 1, group
            sizes[len(group)] += 1
    assert sizes == expected_groups
    print(f"{n} labels, {len(lines)} distinct directions, "
          f"planes with at least three by size {dict(sizes)}. PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the certificate assertions.")
    check(7, 1, 385, {22: 35})
    check(8, 0, 280, {10: 56})
