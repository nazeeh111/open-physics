"""Boundary axes and the two successive interiors of a dodecahedral region."""
from collections import Counter, defaultdict
from itertools import combinations

from reduce import opposite, SEAM
from contacts import pair

SOLID = {SEAM, "12-", "12-01", "12-0123", "12-012345", "12-01235b"}
ALL = tuple(range(12))


def orbit(graph, slots):
    return min(tuple(sorted(g[i] for i in slots)) for g in graph.group)


def boundary(graph, slots):
    """Check a triangulated link disk and find its six boundary vertices."""
    edges = {pair(i, j) for i in slots for j in graph.N[i] & slots}
    faces = [q for q in graph.cycles if set(q) <= slots and q[0] < q[1] < q[2]]
    assert len(slots) - len(edges) + len(faces) == 1
    assert all(len(slots & graph.N[i] & graph.N[j]) in (1, 2) for i, j in edges)
    bd = {pair(i, j) for i, j in edges if len(slots & graph.N[i] & graph.N[j]) == 1}
    vertices = {i for e in bd for i in e}
    assert len(bd) == len(vertices) == 6
    start = min(vertices)
    seq = [start]
    while len(seq) < 6:
        seq.append(min(i for i in vertices - set(seq) if pair(seq[-1], i) in bd))
    assert pair(seq[-1], start) in bd
    seen = {start}
    for _ in slots:
        seen.update({j for i in seen for j in graph.N[i] & slots})
    assert seen == slots
    for i in slots:
        link = graph.N[i] & slots
        seen = {min(link)}
        for _ in link:
            seen.update({j for k in seen for j in graph.N[k] & link})
        assert seen == link
    return seq


def block(x):
    return x.dodeca - {2, 3} if x.name == SEAM else x.dodeca


def axis_test(x):
    graph, slots = x.sphere, block(x)
    seq = boundary(graph, slots)
    # A label counts the number of dodecahedral tetrahedra at the edge.
    word = [len(graph.N[i] & slots) - 1 for i in seq]
    assert word[:3] == word[3:]
    assert sorted(word[:3]) in ([1, 2, 3], [2, 2, 3], [2, 3, 3])
    for i in range(3):
        if sorted(word[j] for j in range(3) if j != i) == [2, 3]:
            assert opposite(x, seq[i], seq[i+3])
    if x.name == SEAM:
        assert {seq[i] for i, a in enumerate(word) if a == 1} == {10, 11}
    print(x.name, "boundary", seq, "edge labels", word)


def visit(graph, options, table):
    """Enumerate compatible choices at all 12 slots by intersecting bit masks."""
    full = [(1 << len(opts)) - 1 for opts in options]
    mask = {}
    for j in ALL:
        for i in graph.N[j]:
            mask[j, i] = [
                sum(1 << k for k, z in enumerate(options[i]) if table(i, z, j, w))
                for w in options[j]
            ]

    def extend(rest, assigned, candidates):
        if not rest:
            yield tuple(assigned[i] for i in ALL)
            return
        j = min(rest, key=lambda i: candidates[i].bit_count())
        d = candidates[j]
        while d:
            bit = d & -d
            d -= bit
            k = bit.bit_length()-1
            pending = candidates.copy()
            for i in graph.N[j] & rest:
                pending[i] &= mask[j, i][k]
                if not pending[i]:
                    break
            else:
                yield from extend(rest - {j}, {**assigned, j: options[j][k]}, pending)

    yield from extend(set(ALL), {}, full)


def first(full, edges):
    """Compatibility at a site having twelve dodecahedral neighbours."""
    graph = full.sphere
    index = defaultdict(set)
    for (x, i), records in edges.items():
        if x.name not in SOLID:
            continue
        for y, I, f in records:
            for g in y.group:
                index[x, i, y, g[I]].add(tuple(g[b] if b >= 0 else -1 for b in f))

    def table(i, u, j, v):
        y, I, f = u
        z, J, g = v
        a, b = graph.N[i] & graph.N[j]
        return any(h[I] == J and h[f[a]] == g[a] and h[f[b]] == g[b]
                   for h in index[y, f[j], z, g[i]])

    opts = [edges[full, i] for i in ALL]
    assert all(y.name in SOLID for row in opts for y, I, f in row)
    count = Counter()
    for row in visit(graph, opts, table):
        inner = [i for i, (y, I, f) in enumerate(row) if y == full]
        count[orbit(graph, inner)] += 1
    print("First interior", dict(sorted(count.items())))
    return set(count)


def second(graph, allowed):
    """Common link bits on edges at a site in the second interior."""
    sets = {frozenset(g[i] for i in slots) for slots in allowed for g in graph.group}
    # By flag transitivity put the center at slot 0 in each neighbouring
    # icosahedron and align the cycle once. Keep all transported markings.
    assert len(graph.group) == len(graph.cycles)
    assert len({(g[0], g[1], g[2]) for g in graph.group}) == len(graph.cycles)
    sets = [s for s in sets if 0 in s and graph.N[0] <= s]
    opts = []
    for i in ALL:
        j = min(graph.N[i])
        k = min(graph.N[i] & graph.N[j])
        f = dict(zip(graph.cycles[i, j, k], graph.cycles[0, 1, 2]))
        row = []
        for s in sets:
            records = {}
            for l in graph.N[i]:
                a = min(graph.N[i] & graph.N[l])
                seq = graph.cycles[f[l], 0, f[a]]
                records[l] = tuple(q in s for q in seq)
            row.append((len(s) == 12, records))
        opts.append(row)

    def table(i, u, j, v):
        return u[1][j] == v[1][i]

    count = Counter()
    for row in visit(graph, opts, table):
        inner = [i for i, (full, _) in enumerate(row) if full]
        count[orbit(graph, inner)] += 1
    print("Second interior", dict(sorted(count.items())))
    return set(count)


def check(live, edges):
    core = [x for x in live if x.name in SOLID]
    assert len(core) == 6
    for x in core:
        faces = [set(q) for q in x.sphere.cycles if set(q) <= x.dodeca]
        assert set.union(*faces) == block(x)
        for i in block(x):
            for y, I, f in edges[x, i]:
                assert y in core and I in block(y)
                if x.name == SEAM and i in {10, 11}:
                    assert y.name == SEAM and I in {10, 11}
        if x.mark:
            axis_test(x)
    (full,) = [x for x in core if not x.mark]
    graph = full.sphere
    pattern = first(full, edges)
    expected = {orbit(graph, x.dodeca) for x in core if x.name in {"12-", "12-0123", "12-012345"}}
    expected.update({(0, 5), (0, 1, 3, 5)})
    assert pattern == expected
    assert opposite(full, 0, 5)
    s = {0, 1, 3, 5}
    assert {pair(i, j) for i in s for j in graph.N[i] & s} == {(0, 1), (1, 3), (3, 5)}
    assert second(graph, pattern) == {(0, 5), ALL}
