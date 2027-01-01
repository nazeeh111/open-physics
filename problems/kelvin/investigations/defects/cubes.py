"""Exact local arithmetic for orthogonal line configurations on the cubic grid."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import isqrt

ZERO = (0, 0, 0)
AXES = tuple(tuple(int(k == i) for i in range(3)) for k in range(3))
CORNERS = tuple(product((0, 1), repeat=3))
SCALE = 10**12


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def mul(k, x):
    return tuple(k * a for a in x)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def cross(x, y):
    a, b, c = x
    i, j, k = y
    return b * k - c * j, c * i - a * k, a * j - b * i


def det(x, y, z):
    return dot(x, cross(y, z))


def norm2(x):
    return dot(x, x)


def length(x):
    v = F(norm2(x)) * SCALE**2
    return isqrt(v.numerator // v.denominator)


def cube_matchings(left=CORNERS):
    """Coordinates are doubled in the combinatorial enumeration."""
    if not left:
        yield ()
        return
    a, *more = left
    for rest in cube_matchings(more):
        yield (mul(2, a),) + rest
    for b in more:
        if norm2(sub(a, b)) == 1:
            for rest in cube_matchings([v for v in more if v != b]):
                yield (add(a, b),) + rest


def orbit(points):
    for axes in permutations(range(3)):
        for signs in product((-1, 1), repeat=3):
            yield tuple(
                sorted(
                    tuple(1 + s * (v[a] - 1) for a, s in zip(axes, signs))
                    for v in points
                )
            )


def cases():
    return Counter(min(orbit(m)) for m in cube_matchings())


def solve3(p, q, r):
    a, h = p
    b, g = q
    c, t = r
    d = det(a, b, c)
    if d:
        num = add(add(mul(h, cross(b, c)), mul(g, cross(c, a))), mul(t, cross(a, b)))
        return tuple(F(v, d) for v in num)


def hull(P, N):
    """Exact monotone chain on the face plane, positive with respect to N."""
    k = next(i for i, v in enumerate(N) if v)
    a = (k + 1) % 3
    b = (k + 2) % 3
    order = sorted(set(P), key=lambda v: (v[a], v[b]))

    def chain(points):
        H = []
        for x in points:
            while len(H) >= 2 and det(AXES[k], sub(H[-1], H[-2]), sub(x, H[-2])) <= 0:
                H.pop()
            H.append(x)
        return H[:-1]

    ring = chain(order) + chain(order[::-1])
    if len(ring) < 3:
        return ()
    if N[k] < 0:
        ring.reverse()
    return tuple(ring)


def area(P):
    edges = zip(P, P[1:] + P[:1])
    vectors = [cross(x, y) for x, y in edges]
    return tuple(sum(c) * F(1, 2) for c in zip(*vectors))


def center(P):
    return tuple(F(sum(c), len(P)) for c in zip(*P))


def weight(x):
    return F(992105, 10**8) if all(v != F(1, 2) for v in x) else 0


def target(x):
    return F(1, 8) if weight(x) else F(1, 4)


def local(X, i):
    site = X[i]
    planes = {
        j: (mul(2, sub(y, site)), norm2(y) - norm2(site) + weight(site) - weight(y))
        for j, y in enumerate(X)
        if j != i
    }
    for k, e in enumerate(AXES):
        for s in (-1, 1):
            planes[k, s] = (mul(s, e), int(s > 0))
    vertices = set()
    for tr in combinations(planes.values(), 3):
        v = solve3(*tr)
        if v and all(dot(n, v) <= h for n, h in planes.values()):
            vertices.add(v)
    vol = 0
    faces = {}
    for j, (n, h) in planes.items():
        P = hull([v for v in vertices if dot(n, v) == h], n)
        if not P:
            continue
        A = area(P)
        assert dot(n, A) > 0 and cross(n, A) == ZERO
        assert all(dot(n, v) == h for v in P)
        vol += dot(A, sub(P[0], site)) / 3
        if isinstance(j, tuple):
            k, s = j
            assert site[k] in [int(s > 0), F(1, 2)]
            if site[k] != F(1, 2):
                continue
        faces[j] = P
    return vol, faces


@lru_cache(None)
def geometry(matching):
    X = tuple(mul(F(1, 2), x) for x in matching)
    V, P = zip(*(local(X, i) for i in range(len(X))))
    assert sum(V) == 1 and sum(map(target, X)) == 1
    cost = 0
    for i, row in enumerate(P):
        for j, f in row.items():
            if isinstance(j, int):
                assert set(f) == set(P[j][i])
                assert add(area(f), area(P[j][i])) == ZERO
            cost += length(area(f))
    return X, V, P, cost


def transport(X, V, P):
    """A symmetric volume transfer using cone volumes as conductances."""
    n = len(X)
    G = [[F() for _ in X] for _ in X]
    for i, row in enumerate(P):
        for j, face in row.items():
            if isinstance(j, int):
                g = dot(area(face), sub(X[j], X[i])) / 3
                assert g > 0
                G[i][j] = -g
                G[i][i] += g
    b = [v - target(x) for v, x in zip(V, X)]
    H = [a[1:] + [d] for a, d in zip(G[1:], b[1:])]
    for i in range(n - 1):
        assert H[i][i] > 0
        H[i] = [v / H[i][i] for v in H[i]]
        for j in range(n - 1):
            if j != i:
                H[j] = [v - H[j][i] * u for v, u in zip(H[j], H[i])]
    u = [F()] + [row[-1] for row in H]
    Q = [[G[i][j] * (u[j] - u[i]) for j in range(n)] for i in range(n)]
    assert list(map(sum, Q)) == b
    return Q


def depth(p):
    return min(min(t, 1 - t) for t in p)


def repaired(X, V, P):
    """Repair volumes and bound the correction near the cube boundary."""
    Q = transport(X, V, P)
    lo = hi = 0
    alpha = shell = 0
    for i, row in enumerate(P):
        for j, face in row.items():
            A = area(face)
            if not isinstance(j, int) or Q[i][j] == 0:
                lo += length(A)
                hi += length(A) + 1
                continue
            if i > j:
                continue
            c = center(face)
            donor = X[i] if Q[i][j] > 0 else X[j]
            a = 3 * Q[i][j] / dot(A, sub(c, donor))
            assert 0 < a < 1
            alpha = max(alpha, a)
            o = add(c, mul(a, sub(donor, c)))
            # Every tetrahedron from the center of this face to an edge
            # and the new apex has two vertices strictly inside the cube.
            assert depth(c) > 0 and depth(o) > 0
            shell += 3 * abs(Q[i][j]) / (depth(c) * depth(o))
            delta = 0
            for x, y in zip(face, face[1:] + face[:1]):
                T = mul(F(1, 2), cross(sub(x, o), sub(y, o)))
                assert dot(T, sub(o, X[i])) > 0 and dot(T, sub(X[j], o)) > 0
                lo += 2 * length(T)
                hi += 2 * (length(T) + 1)
                delta += dot(T, sub(x, X[i])) / 3
            assert delta == dot(A, sub(c, X[i])) / 3 - Q[i][j]
    return lo, hi, alpha, shell


def cones(X, P, subdivide):
    # Each cone is incident to one label on every exterior square it meets.
    # The polygonal bases shared by two power cells have opposite orientation.
    regions = []
    sides = defaultdict(list)
    volume = 0
    for i, row in enumerate(P):
        for f in row.values():
            bases = (
                [f]
                if not subdivide
                else [(x, y, center(f)) for x, y in zip(f, f[1:] + f[:1])]
            )
            for b in bases:
                region = len(regions)
                regions.append(i)
                height_area = dot(area(b), sub(b[0], X[i]))
                assert height_area > 0
                volume += height_area / 3
                closure = ZERO
                for g in [b] + [(X[i], y, x) for x, y in zip(b, b[1:] + b[:1])]:
                    a = area(g)
                    assert a != ZERO
                    closure = add(closure, a)
                    sides[tuple(sorted(g))].append((region, a))
                assert closure == ZERO
    assert volume == 1
    ext = []
    inside = []
    for g, t in sides.items():
        if len(t) == 1:
            assert any(all(x[k] == s for x in g) for k in range(3) for s in range(2))
            ext += t
        else:
            assert len(t) == 2 and add(t[0][1], t[1][1]) == ZERO, (g, t)
            inside.append((t[0][0], t[1][0], t[0][1]))
    for e in AXES:
        for sign in (-1, 1):
            assert sum(max(0, sign * dot(a, e)) for _, a in ext) == 1
    return regions, ext, inside
