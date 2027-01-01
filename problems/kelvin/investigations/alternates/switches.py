"""Exact intersections and connectivity at horizontal cuts through the wheel tiling."""

import json
from collections import defaultdict
from fractions import Fraction as F

import slabs as s

R = s.R
ZERO = s.field(0)
ORIGIN = (ZERO, ZERO)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def direction(i):
    # Unit vectors at multiples of 30 degrees, in Q(sqrt(3)).
    a, b = s.field(1), ZERO
    for _ in range(i % 12):
        a, b = (R * a - b) / 2, (a + R * b) / 2
    return a, b


def area(P):
    return sum((det(a, b) for a, b in s.cyclic(P)), ZERO) / 2


def wheel(doc, bit):
    q = doc["scale"]
    tiles = []
    for k in range(6):
        i = 2 * k + bit
        v = s.mul(direction(i), 2)
        tiles.extend([(1, i, i + 3, ORIGIN), (0, i + 4, i + 1, v), (2, i - 1, i + 2, v)])
    # The local prism index is 3*k plus 0, 1 or 2 for the inner triangle,
    # square or outer triangle. Include the square's reflection.
    cells = defaultdict(list)
    for tile_id, (kind, ix, iy, O) in enumerate(tiles):
        a, b = direction(ix), direction(iy)
        n = 4 if kind == 0 else 3
        Z = s.field(1) if n == 4 else R
        corners = [(0, 0), (2, 0), (2, 2), (0, 2)] if n == 4 else [(0, 0), (2, 0), (1, R)]

        def move(p):
            return add(O, add(s.mul(a, p[0]), s.mul(b, p[1])))

        names, points, faces = doc["pieces"][kind]
        for i, j, _, ids in faces:
            if j != -1 - n - ix % 2:
                continue
            label = names[i]
            if label[0] == "v":
                continue
            index = int(label[1])
            if label[0] == "e":
                key = move(s.mul(add(corners[index], corners[(index + 1) % n]), F(1, 2)))
            else:
                key = (tile_id, label)
            P = [move((F(points[d][0], q), F(points[d][1], q) * Z)) for d in ids]
            if area(P) < 0:
                P.reverse()
            assert area(P) > 0
            for u, v in s.cyclic(P):
                assert all(not det(s.sub(v, u), s.sub(w, u)) < 0 for w in P)
            cells[key].append((tile_id, label, P))
    inner = {}
    boundary = {}
    for key, parts in cells.items():
        identity = tuple((t, k) for t, k, _ in parts)
        row = [P for t, k, P in parts]
        if isinstance(key[1], str):
            assert len(row) == 1
        elif len(row) == 1:
            boundary[key] = row
            continue
        else:
            assert len(row) == 2
        assert identity not in inner
        inner[identity] = row
    assert len(inner) == 30 and len(boundary) == 6
    return inner, boundary


def overlap(P, Q):
    # Clip the first convex polygon against the directed edges of the second.
    K = P
    for a, b in s.cyclic(Q):
        d = s.sub(b, a)
        out = []
        for u, v in s.cyclic(K):
            x = det(d, s.sub(u, a))
            y = det(d, s.sub(v, a))
            if not x < 0:
                out.append(u)
            if x * y < 0:
                out.append(add(u, s.mul(s.sub(v, u), x / (x - y))))
        K = out
    v = area(K)
    assert not v < 0
    return v


def match():
    # Five pairings at a single sector and all their rotations. Ring numbers
    # are taken modulo six. Local coordinates have the order in slabs.json.
    def label(k, *rows):
        return tuple(sorted(((3 * k + t) % 18, w) for t, w in rows))

    for k in range(6):
        yield label(k, (0, "e2"), (3, "e0")), label(k, (0, "k0"))
        yield label(k, (0, "e1"), (1, "e0")), label(k, (-2, "k0"))
        yield label(k, (1, "k1")), label(k, (1, "e3"), (2, "e2"))
        yield label(k, (1, "k3")), label(k, (2, "e0"), (-2, "e1"))
        yield label(k, (2, "k0")), label(k, (-2, "k2"))


def increments(doc):
    X, B = wheel(doc, 0)
    Y, C = wheel(doc, 1)
    assert B.keys() == C.keys()
    pairs = list(match())
    assert len(pairs) == 30 and set(X) == {x for x, _ in pairs} and set(Y) == {y for _, y in pairs}

    # Dual prices for the assignment of internal half chambers. Every
    # chosen match has maximal reduced overlap. A turn by a multiple of
    # 60 degrees permutes both lists and preserves this table of prices.
    def value(x, y):
        price = F(1, 5) if len(y) == 1 and y[0][0] % 3 == 0 else F(0)
        return sum((overlap(p, q) for p in X[x] for q in Y[y]), ZERO) - price

    for x, y in pairs[:5]:
        v = value(x, y)
        assert all(not value(x, k) > v for k in Y)
    print("assignment dual checked on five representatives and all 30 partners")
    old = ZERO
    both = ZERO
    A = [(X[x], Y[y]) for x, y in pairs] + [(B[p], C[p]) for p in B]
    for left, right in A:
        cover = sum((overlap(p, q) for p in left for q in right), ZERO)
        assert cover > F(7, 100)
        before = sum((area(p) for p in left + right), ZERO)
        assert not before < 2 * cover
        old += before
        both += cover
    return old - 2 * both


def probe(doc):
    # The horizontal level inside a double slab detects the switch.
    q = doc["scale"]
    names, pts, faces = doc["pieces"][1]
    low, high = [], []
    for i, j, _, ids in faces:
        if j not in (-4, -5) or names[i][0] != "v":
            continue
        for k in ids:
            x, y, _ = pts[k]
            rr = F(x * x + 3 * y * y, q * q)
            if names[i] == "v0":
                (low if j == -4 else high).append((x, y))
                if j == -4:
                    assert rr < F(44, 100) ** 2
            else:
                # Far vertices cannot put a column cap close to the wheel centre.
                assert x + 3 * y > q
    b = doc["side"][1]
    assert set(high) == {(0, 0), (b, 0), (b // 2, b // 2)}
    assert len(low) == 4 and 3 * b * b * 10000 > 4 * 46**2 * q * q


def main():
    a, b = s.main()
    doc = json.loads((s.ROOT / "slabs.json").read_text())
    probe(doc)
    cost = increments(doc)
    h = F(doc["height"], doc["scale"])

    # Outward rounding using rational comparisons in the field.
    def integer_floor(x):
        l, r = 0, 10**18
        while r > l + 1:
            k = (l + r) // 2
            if x < k:
                r = k
            else:
                l = k
        assert not x < l and x < r
        return l

    v = integer_floor(cost * 10**15)
    print("30 interior and six boundary matches, each overlap exceeds 0.07")
    print("raw symmetric difference x 10^15 between", v, "and", v + 1)
    bound = (cost * 10**15) * (cost * 10**15) * (cost * 10**15)
    lo, hi = 0, 10**15
    while hi > lo + 1:
        k = (lo + hi) // 2
        if (97 * k) ** 3 * (s.M * h) * (s.M * h) > bound:
            hi = k
        else:
            lo = k
    assert (97 * hi) ** 3 * (s.M * h) * (s.M * h) > bound
    assert not (97 * lo) ** 3 * (s.M * h) * (s.M * h) > bound
    print("full area increment per transition fraction x 10^15 between", lo, "and", hi)
    L = a + lo // 512
    U = b + (hi + 511) // 512
    print("one transition per 512 steps, mean full area x 10^15 between", L, "and", U)
    assert U < 5306 * 10**12


if __name__ == "__main__":
    main()
