"""Three exact polyhedral templates with shared side traces.

Coordinates in the triangle are stored with y divided by sqrt(3).
The transfer arithmetic is in Q(sqrt(3)); no solver is needed.
"""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Enable assertions")


@dataclass(frozen=True)
class Field:
    a: F = F()
    b: F = F()

    def __add__(self, o):
        z = field(o)
        return Field(self.a + z.a, self.b + z.b)

    __radd__ = __add__

    def __neg__(self):
        return Field(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-o)

    def __rsub__(self, o):
        return -self + o

    def __mul__(self, o):
        z = field(o)
        return Field(self.a * z.a + 3 * self.b * z.b, self.a * z.b + self.b * z.a)

    __rmul__ = __mul__

    def __truediv__(self, o):
        z = field(o)
        denom = z.a * z.a - 3 * z.b * z.b
        return self * Field(z.a / denom, -z.b / denom)

    def __gt__(self, o):
        z = self - o
        a, b = z.a, z.b
        if a >= 0 and b >= 0:
            return bool(a or b)
        if a <= 0 and b <= 0:
            return False
        return a * a > 3 * b * b if a > 0 else a * a < 3 * b * b

    def __lt__(self, o):
        return field(o) > self


def field(x):
    return x if isinstance(x, Field) else Field(F(x))


R = Field(F(0), F(1))
M = (48 + 28 * R) / 97
T = (R - 5 * M / 4) / 3
U = (R - 17 * M / 12) / 2
A = (M - 2 * U - T) / 2
B = (M - 3 * T) / 2
assert 2 * A + 2 * U + T == 2 * B + 3 * T == M
assert 6 * M + 4 * A + 4 * B == field(8)
assert 5 * M / 4 + M / 6 + 2 * U == 5 * M / 4 + 3 * T == R
assert all(v > 0 for v in (T, U, A, B))
GRID = 10**17
ROOT = Path(__file__).resolve().parent


def sub(u, v):
    return tuple(a - b for a, b in zip(u, v))


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def mul(u, k):
    return tuple(a * k for a in u)


def cross(u, v):
    return tuple(u[i - 2] * v[i - 1] - u[i - 1] * v[i - 2] for i in range(3))


def mean(U):
    return tuple(sum(v) / len(U) for v in zip(*U))


def cyclic(P):
    return zip(P, P[1:] + P[:1])


def segments(doc):
    a, b, c, h = [F(t, doc["scale"]) for t in doc["side"]]
    assert 0 < a < F(2, 5) and F(1, 2) < b < c < 1 and 0 < h < 1
    # At the two cap levels the corner limits on a side are a and b.
    P = [
        [(0, 0), (a, 0), (c, h), (b, 1), (0, 1)],
        [(a, 0), (2 - a, 0), (2 - c, h), (c, h)],
        [(b, 1), (2 - b, 1), (2 - c, h), (c, h)],
    ]
    P.append([(2 - x, y) for x, y in P[0]])

    def cycle(edges):
        return frozenset(frozenset(e) for e in cyclic(edges))

    return list(map(cycle, P))


def trace(names, faces, Y, n, doc):
    required = segments(doc)
    corners = [(0, 0), (2, 0), (2, 2), (0, 2)] if n == 4 else [(0, 0), (2, 0), (1, 1)]
    cap_marks = set()
    for edge, (x, y) in enumerate(cyclic(corners)):
        reverse = int(n == 4 and edge % 2)
        role = [f"v{edge}", f"e{edge}", f"k{edge}" if n == 4 else "k0", f"v{(edge + 1) % n}"]
        records = {}
        for i, j, _, ids in faces:
            if j != -1 - edge:
                continue
            boundary = []
            for k in ids:
                u, v, z = Y[k]
                s = (
                    F(2) * (u - x[0]) / (y[0] - x[0])
                    if y[0] != x[0]
                    else F(2) * (v - x[1]) / (y[1] - x[1])
                )
                assert (u, v) == tuple(a + (b - a) * s / 2 for a, b in zip(x, y))
                boundary.append((s, 1 - z if reverse else z))
            assert names[i] in role and names[i] not in records
            records[names[i]] = frozenset(frozenset(e) for e in cyclic(boundary))
        assert [records[k] for k in role] == required
    for i, j, _, ids in faces:
        if j >= -n:
            continue
        cap = -1 - j - n
        assert cap in (0, 1) and all(Y[k][2] == cap for k in ids)
        cap_marks.add((names[i], cap))
    expected = set()
    for i in range(n):
        expected.update([(f"v{i}", 0), (f"v{i}", 1)])
        z = int(n == 4 and i % 2)
        expected.add((f"e{i}", z))
        expected.add((f"k{i}" if n == 4 else "k0", 1 - z))
    assert cap_marks == expected
    # At the central vertex of an inner triangle the upper cap on
    # the column is exactly the triangle from the two side endpoints.
    if n == 3:
        f = [k for i, j, _, k in faces if j == -5 and names[i] == "v0"]
        assert len(f) == 1 and len(f[0]) == 3


def inside(x, n, strict=False):
    u, v, w = x
    slacks = [v, 2 - v, u, 2 - u] if n == 4 else [v, u - v, 2 - u - v]
    slacks.extend((w, 1 - w))
    return all(t > 0 if strict else not (t < 0) for t in slacks)


def target(k, name):
    r, i = name[0], int(name[1])
    if r == "e":
        return M / 4
    if r == "k":
        return M / 2
    if k == 0:
        return A if i < 2 else B
    if k == 1:
        return U if i else M / 6
    return T


def area_floor(x):
    # Exact comparisons bracket the floor of GRID sqrt(x).
    assert x > 0
    a = 10**36
    b = isqrt(3 * a * a)
    low = x.a + x.b * F(b + int(x.b < 0), a)
    t = isqrt(low * GRID**2 // 1)
    assert not x * GRID**2 < t * t and x * GRID**2 < (t + 1) ** 2
    return t


def template(doc, k):
    q = doc["scale"]
    h = F(doc["height"], q)
    n = 4 if k == 0 else 3
    weight = field(1) if n == 4 else R
    names, pts, faces = doc["pieces"][k]
    Y = [tuple(F(a, q) for a in p) for p in pts]
    assert all(len(p) == 3 and inside(p, n) for p in Y)
    expected = {f"{r}{i}" for i in range(n) for r in "ve"}
    expected.update(f"k{i}" for i in range(n if n == 4 else 1))
    assert len(names) == len(expected) and set(names) == expected
    trace(names, faces, Y, n, doc)
    count = len(names)
    rims = [Counter() for _ in names]
    sums = [field(0) for _ in names]
    centers = []
    graph = defaultdict(list)
    for l, (i, j, C, ids) in enumerate(faces):
        assert 0 <= i < count and -n - 2 <= j < count and j != i
        assert len(ids) == len(set(ids)) >= 3 and all(0 <= i < len(Y) for i in ids)
        P = [Y[t] for t in ids]
        center = tuple(F(x, q) for x in C) if j >= 0 else mean(P)
        assert len(center) == 3 and inside(center, n, j >= 0)
        centers.append(center)
        norm = [F(0)] * 3
        for a, b in cyclic(ids):
            rims[i][a, b] += 1
            if j >= 0:
                rims[j][b, a] += 1
            norm = [x + y for x, y in zip(norm, cross(Y[a], Y[b]))]
        # Six times the signed volume contribution at the origin.
        v = weight * dot(center, norm) / 6
        sums[i] += v
        if j >= 0:
            sums[j] -= v
            d = max(range(3), key=lambda r: abs(norm[r]))
            assert norm[d]
            g = weight * norm[d] / 6
            graph[i].append((j, l, d, -g))
            graph[j].append((i, l, d, g))
    # A connected dual graph of oriented boundary polygons makes the
    # open tetrahedra of the coned fragment connected across their faces.
    for cell in range(count):
        stars = [{frozenset(e) for e in cyclic(ids)} for i, j, _, ids in faces if cell in (i, j)]
        known = stars.pop()
        while stars:
            pos = next((i for i, v in enumerate(stars) if v & known), None)
            assert pos is not None
            known.update(stars.pop(pos))
    apex = []
    for rim in rims:
        assert rim and all(rim[b, a] == t == 1 for (a, b), t in rim.items())
        V = {a for a, b in rim}
        P = mean([Y[t] for t in sorted(V)])
        assert inside(P, n, True)
        apex.append(P)
    goal = [target(k, z) for z in names]
    res = [x - y for x, y in zip(goal, sums)]
    assert sum(res) == field(0)
    parent = {0: None}
    queue = [0]
    for i in queue:
        for j, l, d, g in graph[i]:
            if j not in parent:
                parent[j] = (i, l, d, g)
                queue.append(j)
    assert len(queue) == count
    for j in queue[:0:-1]:
        i, l, d, g = parent[j]
        X = list(centers[l])
        X[d] += res[j] / g
        centers[l] = tuple(X)
        res[i] += res[j]
    assert res[0] == field(0)
    total = [field(0) for _ in names]
    lower = 0
    terms = 0
    for (i, j, _, ids), z in zip(faces, centers):
        assert inside(z, n, j >= 0)
        for a, b in cyclic(ids):
            normal = cross(sub(Y[a], z), sub(Y[b], z))
            u = weight * dot(normal, sub(z, apex[i])) / 6
            assert u > 0
            total[i] += u
            if j >= 0:
                v = weight * dot(normal, sub(apex[j], z)) / 6
                assert v > 0
                total[j] += v
                side = 2
            else:
                side = int(names[i][0] == ("v" if j < -n else "k"))
            if side:
                x, y, w = map(field, normal)
                squared = (weight * weight * (h * h * x * x + w * w) + h * h * y * y) / 4
                lower += side * area_floor(squared)
                terms += side
    assert total == goal
    print(
        "template",
        k,
        "fragments",
        count,
        "fans",
        len(faces),
        "volume checks",
        len(total),
        "area x 10^17 in",
        lower,
        lower + terms,
    )
    return lower, lower + terms


def scale(x, height):
    # Verify floor of x*10^15/(97*GRID*(M*height)^(2/3)).
    a = (x * 10**15) ** 3
    b = (97 * GRID) ** 3 * M * M * height * height
    l, r = 0, 10**18
    while r > l + 1:
        m = (l + r) // 2
        if m**3 * b > a:
            r = m
        else:
            l = m
    assert not b * l**3 > a and b * r**3 > a
    return l


def main():
    doc = json.loads((ROOT / "slabs.json").read_text())
    assert len(doc["pieces"]) == 3 and doc["height"] > 0 and doc["scale"] > 0
    results = [template(doc, k) for k in range(3)]
    h = F(doc["height"], doc["scale"])
    a, b = [scale(2 * sum(k * t for k, t in zip([6, 6, 8], row)), h) for row in zip(*results)]
    print("constant-column mean full area x 10^15 between", a, "and", b + 1)
    assert 53055 * 10**11 < a < b + 1 < 53056 * 10**11
    return a, b + 1


if __name__ == "__main__":
    main()
