"""The mixed apex charts and their piecewise affine coordinates.

Move labels come from the companion proofs/walks.json. Every test is exact.
Coordinates below are in quarter units, including the central coordinate.
"""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import sys

import reduce
from contacts import pair

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "proofs"))
import assembly as group


def transition_model():
    charts = next(group.systems())[1]
    moves, degrees, flags = group.flags(charts)
    assert len(moves) == 188
    ids = {}
    for h, (x, *t) in enumerate(flags):
        graph, mark, types = charts[x]
        for g in graph.grp:
            if {pair(g[i], g[j]) for i, j in mark[1]} != mark[1]:
                continue
            if not all(types[g[i]] == types[i] for i in range(graph.n)):
                continue
            key = x, *(g[i] for i in t)
            assert ids.setdefault(key, h) == h
    return charts, moves, degrees, flags, ids


def hub_state(x, seq, phase, model):
    """Place a marked wedge into the 12-slot model ring."""
    charts, _, _, _, ids = model
    _, s, names = charts["P"]
    types = tuple(phase*((x.n-2)//2) + "PP")
    direction = 1 if phase == "CB" else -1

    def delta(i, j, ring):
        return (j-i+2) % ring - 2

    candidates = set()
    for (title, *p), h in ids.items():
        if title != "P":
            continue
        if any(types[i] != names[j] or (i >= x.n-2) != (j >= 12)
               for i, j in zip(seq, p)):
            continue
        if any((pair(seq[i], seq[j]) in x.mark) != (pair(p[i], p[j]) in s[1])
               for i, j in combinations(range(3), 2)):
            continue
        if all(delta(seq[i], seq[j], x.n-2)*direction == delta(p[i], p[j], 12)
               for i, j in combinations(range(3), 2) if max(seq[i], seq[j]) < x.n-2):
            candidates.add(h)
    (h,) = candidates
    return h


def projection(role, labels, model):
    charts, _, _, _, ids = model
    tables = {}
    for x, title in role.items():
        if title == "P":
            tables[x] = [(tuple(p*((x.n-2)//2) + "PP"),
                          {t: hub_state(x, t, p, model) for t in x.sphere.cycles})
                         for p in ("BC", "CB")]
        else:
            graph, s, names = charts[title]
            types = labels[x]
            augmented = set(x.mark) | {pair(i, j) for i, j in combinations(range(x.n), 2)
                                       if types[i] == types[j] == "P"}
            lifts = [g for g in graph.grp
                     if {pair(g[i], g[j]) for i, j in augmented} == s[1]
                     and all(types[i] == names[g[i]] for i in range(x.n))]
            row = {}
            for t in x.sphere.cycles:
                (h,) = {ids[title, *(g[i] for i in t)] for g in lifts}
                row[t] = h
            tables[x] = [(types, row)]
        # Check covariance under the stabilizer of the original chart.
        for g in x.group:
            for types, row in tables[x]:
                assert any(all(other[g[i]] == types[i] for i in range(x.n)) and
                           all(target[tuple(g[i] for i in t)] == h for t, h in row.items())
                           for other, target in tables[x])
    return tables


def check_projection(edges, role, labels, model):
    charts, moves, degrees, flags, ids = model
    tables = projection(role, labels, model)
    tally = Counter()
    for x, opts in tables.items():
        for types, row in opts:
            for (i, j, k), h in row.items():
                (r,) = (x.sphere.N[i] & x.sphere.N[j]) - {k}
                assert moves[h][1:] == [row[j, i, k], row[i, k, j], row[i, j, r]]
                assert degrees[h] == (6 if role[x] == types[i] == "P"
                                      else len(x.sphere.N[i]))
                ok = False
                for y, I, f in edges[x, i]:
                    if y not in tables or types[i] != role[y]:
                        continue
                    for z, cross in tables[y]:
                        if z[I] != role[x] or any(types[a] != z[f[a]] for a in x.sphere.N[i]):
                            continue
                        assert moves[h][0] == cross[I, f[j], f[k]]
                        ok = True
                        tally[role[x], role[y]] += 1
                assert ok
    print("All", sum(tally.values()), "label-compatible crossings follow the mixed transitions.")


def act(g, v):
    U, (x, y), s = g
    a, b = group.vec(U, v[:2])
    return 4*x+a, 4*y+b, 4*s + group.det(U)*v[2] + x*b-y*a


def inverse(g):
    U, x, s = g
    a, b, c, d = U
    e = group.det(U)
    V = tuple(e*z for z in (d, -b, -c, a))
    return V, tuple(-u for u in group.vec(V, x)), -e*s


def minus(a, b):
    return tuple(x-y for x, y in zip(a, b))


def determinant(a, b, c):
    return sum(a[j]*(b[j-2]*c[j-1] - b[j-1]*c[j-2]) for j in range(3))


def norm(u):
    x, y = u[:2]
    return x*x + x*y + y*y


def geometry(model):
    _, moves, degrees, flags, _ = model
    raw = json.loads((ROOT / "proofs" / "walks.json").read_text())["mixed"]
    labels = [[group.read_label(g) for g in row] for row in raw]
    assert len(labels) == len(moves) and all(len(row) == 4 for row in labels)
    for row in labels:
        for g in row:
            assert group.mult(g, inverse(g)) == group.I
            assert all(norm(group.vec(g[0], e)) == norm(e)
                       for e in ((1, 0), (0, 1), (1, 1)))

    def walk(h, path):
        a = group.I
        for j in path:
            a = group.mult(a, labels[h][j])
            h = moves[h][j]
        return h, a

    for i in range(len(moves)):
        for word in group.cycles(moves, degrees, i):
            assert walk(i, word) == (i, group.I)

    origin = dict(A=(0, 4, 0), B=(0, 2, 4), C=(1, 1, 0), P=(0, 0, 2))
    centers = {}
    for title, v in origin.items():
        start = next(i for i, f in enumerate(flags) if f[0] == title)
        frames = {start: group.I}
        queue = [start]
        for i in queue:
            for j in (1, 2, 3):
                h = moves[i][j]
                if h not in frames:
                    queue.append(h)
                    frames[h] = group.mult(frames[i], labels[i][j])
        for i, a in frames.items():
            assert flags[i][0] == title
            centers[i] = act(inverse(a), v)

    def vertex(i, path):
        h, a = walk(i, path)
        return act(a, centers[h])

    tetra = [[vertex(i, w) for w in ((), (0,), (1, 0), (2, 1, 0))]
             for i in range(len(moves))]
    signs = [determinant(*(minus(p, t[0]) for p in t[1:])) for t in tetra]
    assert min(map(abs, signs)) > 0
    for i, t in enumerate(tetra):
        for j in range(4):
            h = moves[i][j]
            other = [act(labels[i][j], p) for p in tetra[h]]
            if j < 3:
                other[j], other[j+1] = other[j+1], other[j]
                assert other == t
            else:
                assert other[:3] == t[:3]
            assert signs[i]*signs[h] < 0

    # Hub neighbours occupy interleaving half-sectors. A pair of
    # consecutive ring slots spans pi/6. A pair two apart spans pi/3.
    for h, (title, *slots) in enumerate(flags):
        if title != "P":
            continue
        v = [minus(a, tetra[h][0]) for a in tetra[h][1:]]
        for i, j in combinations(range(3), 2):
            if max(slots[i], slots[j]) >= 12:
                continue
            k = (slots[j]-slots[i]) % 12
            x, y = v[i][:2]
            X, Y = v[j][:2]
            twice_dot = 2*(x*X+y*Y) + x*Y+y*X
            factor = {1: 3, 11: 3, 2: 1, 10: 1}[k]
            assert twice_dot > 0 and twice_dot**2 == factor * norm(v[i])*norm(v[j])
            assert x*Y != y*X

    def edge(i):
        start = i
        a, b, _, _ = tetra[i]
        s = minus(b, a)
        rays = []
        u = group.I
        for _ in range(degrees[i]):
            rays.append(minus(act(u, tetra[i][2]), a))
            for k in (2, 3):
                u = group.mult(u, labels[i][k])
                i = moves[i][k]
        assert i == start and u == group.I
        if flags[i][0] == flags[moves[i][0]][0] == "P":
            assert s[:2] == (0, 0) and abs(s[2]) == 4
            for v, w in zip(rays, rays[1:] + rays[:1]):
                x, y = v[:2]
                X, Y = w[:2]
                twice_dot = 2*(x*X+y*Y) + x*Y+y*X
                assert twice_dot > 0 and twice_dot**2 == norm(v)*norm(w)
            return "hub"
        k = next(k for k in range(3) if s[k])
        p = [tuple(v[j]*s[k] - s[j]*v[k] for j in range(3) if j != k) for v in rays]
        winding = 0
        orientations = set()
        for (x, y), (X, Y) in zip(p, p[1:] + p[:1]):
            det = x*Y-y*X
            assert det
            orientations.add(det > 0)
            if y <= 0 < Y and det > 0:
                winding += 1
            if Y <= 0 < y and det < 0:
                winding -= 1
        assert abs(winding) == 1 and len(orientations) == 1
        return degrees[i]

    tally = Counter(edge(i) for i in range(len(moves)))
    assert tally == {5: 160, 6: 24, "hub": 4}
    print("188 affine tetrahedral frames, minimum absolute determinant", min(map(abs, signs)))
    print("Winding one at 184 ordinary edge states. Each hub sector has angle pi/3.")


def check(edges, role, labels):
    model = transition_model()
    check_projection(edges, role, labels, model)
    geometry(model)


if __name__ == "__main__":
    check(*reduce.check())
