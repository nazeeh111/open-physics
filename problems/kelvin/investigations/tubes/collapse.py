"""Exact geometry bounds for collapsing arbitrarily long junction traces.

Run with Python 3.11+ and assertions enabled. No floating point is used.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "investigations" / "refinement"))
from junctions import all_edges, c, d

MINIMUM = F(81, 10000)
RATIO = F(201, 200)
CURVATURE = 3


def norm2(v):
    return c.dot(v, v)


def geometry():
    p, n, q, entries = c.build(d.HERE / "graded66.json")
    assert (p, n, q) == (6, 6, 10**13)
    stars = defaultdict(list)
    arcs = []
    for edge, _ in all_edges(p, n, q, entries):
        for part in range(n):
            P = edge[p * part : p * (part + 1) + 1]
            arcs.append(P)
            V = [tuple(p * x for x in c.sub(b, a)) for a, b in zip(P, P[1:])]
            H = [tuple((p - 1) * x for x in c.sub(b, a)) for a, b in zip(V, V[1:])]
            a2 = min(c.dot(v, w) for v in V for w in V)
            assert a2 >= (q * MINIMUM) ** 2
            assert max(map(norm2, V)) <= RATIO**2 * a2
            assert max(map(norm2, H)) * q**2 <= CURVATURE**2 * a2**2
            stars[tuple(x % (2 * q) for x in P[0])].append(V)
            stars[tuple(x % (2 * q) for x in P[-1])].append(
                [tuple(-x for x in w) for w in reversed(V)]
            )
    assert len(arcs) == 552
    counts = Counter(map(len, stars.values()))
    assert counts == {2: 460, 4: 46}
    for star in stars.values():
        for X, Y in combinations(star, 2):
            assert all(c.dot(v, w) < 0 for v in X for w in Y)
    print("arcs", len(arcs), "stars by valence", sorted(counts.items()))
    print(
        "minimum speed and gap",
        MINIMUM,
        "speed ratio",
        RATIO,
        "second derivative factor",
        CURVATURE,
    )
    return arcs, q


def separation(arcs, q):
    # If two lifted arcs approach within 0.0081, their axis boxes
    # expanded by one grid bin must share a bin (each bin has side 0.1).
    assert q % 10 == 0 and MINIMUM < F(1, 10)
    grid = q // 10
    bins = defaultdict(list)
    for i, P in enumerate(arcs):
        box = [(min(v), max(v)) for v in zip(*P)]
        assert all(h - l < q for l, h in box)
        for z in product(*(range(l // grid - 1, h // grid + 2) for l, h in box)):
            lift = tuple(x // 20 for x in z)
            key = tuple(x % 20 for x in z)
            bins[key].append((i, lift))
    seen = set()
    shared = 0
    for group in bins.values():
        for (i, x), (j, y) in combinations(group, 2):
            # No expanded box can meet any of its nontrivial translates.
            assert i < j
            key = (i, j, c.sub(y, x))
            if key in seen:
                continue
            seen.add(key)
            shift = tuple(2 * q * k for k in key[-1])
            X = arcs[i]
            Y = [c.sub(v, shift) for v in arcs[j]]
            if {X[0], X[-1]} & {Y[0], Y[-1]}:
                shared += 1
                continue
            gap = max(max(min(u) - max(v), min(v) - max(u)) for u, v in zip(zip(*X), zip(*Y)))
            if gap >= q * MINIMUM:
                continue
            # The endpoint pair only suggests a separating direction.
            diff = min((c.sub(u, v) for u in (X[0], X[-1]) for v in (Y[0], Y[-1])), key=norm2)
            margin = min(c.dot(c.sub(u, v), diff) for u in X for v in Y)
            assert margin > 0 and margin**2 >= (q * MINIMUM) ** 2 * norm2(diff)
    assert shared == 460 + 6 * 46
    print(
        "candidate pairs",
        len(seen),
        "incident pairs",
        shared,
        "separated pairs",
        len(seen) - shared,
    )


def distortion():
    radius = F(1, 10**9)
    erosion = F(202, 100)
    assert erosion >= 2 * RATIO
    a = erosion * radius / MINIMUM
    assert 2 * a < 1 and CURVATURE * radius < 1
    L = 1 + 750 * radius
    same = (1 + CURVATURE * erosion * radius) / ((1 - 2 * a) * (1 - CURVATURE * radius))
    root = F(1415, 1000)
    assert root * root >= 2
    adjacent = 1 + root * RATIO * 2 * a / (1 - 2 * a)
    remote = 1 + 2 * (1 + erosion * RATIO) * radius / (MINIMUM - 2 * radius)
    assert max(same, adjacent, remote) <= L
    print(
        "dilation increments x 10^9 rounded up",
        *[-(-(v - 1) * 10**9 // 1) for v in (same, adjacent, remote)],
        "allowed",
        750,
    )
    p = F(d.P, d.D)
    base = F(5288338907786260, 10**15)
    assert 6 + p * (L**3 - 1) < 7
    lower = (base - F(3, 2) * p * (L**3 - 1)) / L**2
    print("tube radius", radius, "mean full area lower bound x 10^12", lower * 10**12 // 1)
    assert lower > F(528833, 10**5)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    separation(*geometry())
    distortion()
