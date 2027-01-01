"""Compare rooted oriented cell neighbourhoods using all wall gluings in the lift."""

import gzip
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def minus(x, y):
    return tuple(a - b for a, b in zip(x, y))


if not __debug__:
    raise SystemExit("Enable assertions")


def neg(x):
    return tuple(-k for k in x)


def add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2])


def network(path):
    """A dart is a directed rim arc on one wall of one chamber.
    Keep three transitions and retain the period shift when crossing walls.
    """
    doc = json.loads(gzip.decompress(path.read_bytes()))
    L = doc["periods"]
    cells = [{} for x in doc["sites"]]
    degree = [0] * len(cells)
    for i, j, a, b, c, _, ring in doc["faces"]:
        t = (a, b, c)
        h = tuple(sum(u * v for u, v in zip(t, z)) for z in zip(*L))
        F = [
            (tuple(x), tuple(z), tuple(y))
            for (x, _, z), (y, _, _) in zip(ring, ring[1:] + ring[:1])
        ]
        G = [(minus(v, h), minus(z, h), minus(u, h)) for u, z, v in F]
        for O, T, R, S, w in [(i, j, F, G, t), (j, i, G[::-1], F[::-1], neg(t))]:
            degree[O] += 1
            for x, y, z in zip(R, R[1:] + R[:1], S):
                assert x not in cells[O]
                cells[O][x] = (y, T, z, w)
    index = [{z: k for k, z in enumerate(row)} for row in cells]
    rows = []
    for i, row in enumerate(cells):
        local = []
        for (u, m, v), (y, T, z, w) in row.items():
            assert cells[T][z][1:] == (i, (u, m, v), neg(w))
            local.append((index[i][y], index[i][v, m, u], T, index[T][z], w))
        assert len(local) == 6 * degree[i] - 12
        rows.append(local)
    return degree, rows


def rooted(row, k):
    """Read the oriented cell map with one origin, advancing and reversing arcs."""
    order = [k]
    ids = [-1] * len(row)
    ids[k] = 0
    code = bytearray()
    for z in order:
        for a in row[z][:2]:
            if ids[a] < 0:
                ids[a] = len(order)
                order.append(a)
            code.append(ids[a])
    assert len(order) == len(row)
    return bytes(code), bytes(order)


def refinement(graphs, d):
    # Darts record where a wall enters a neighbouring cell. One refinement
    # reads that cell in full, keeping the entry orientation.

    forms = [[[rooted(row, i) for i in range(len(row))] for row in G] for D, G in graphs]
    colors = [[[a] * len(row) for a, row in zip(D, G)] for D, G in graphs]
    for distance in range(1, d + 1):
        seen = {}
        profiles = []
        updated = []
        for (D, G), templates, labels in zip(graphs, forms, colors):
            fresh = []
            for i, row in enumerate(G):
                nn = [labels[T][b] for _, _, T, b, _ in row]
                summary = [(code, tuple(nn[j] for j in order)) for code, order in templates[i]]
                fresh.append([seen.setdefault(t, len(seen)) for t in summary])
            profiles.append(Counter(tuple(sorted(h)) for h in fresh))
            updated.append(fresh)
        colors = updated
        a, b = profiles
        x, y = map(lambda g: len(g[0]), graphs)
        assert y % x == 0
        missing = sum((b - Counter({key: n * (y // x) for key, n in a.items()})).values())
        print("depth", distance, "types", len(a), len(b), "unmatched", missing, flush=True)
        yield missing, colors


def layout(graph):
    D, G = graph
    cache = {}

    def setup(i, a):
        key = i, a
        if key not in cache:
            row = G[i]
            desc, order = rooted(row, a)
            inv = [0] * len(row)
            sites = set()
            refs = []
            for h, r in enumerate(order):
                inv[r] = h
                _, _, j, b, w = row[r]
                if (j, w) not in sites:
                    sites.add((j, w))
                    refs.append((j, b, w))
            assert len(refs) == D[i]
            cache[key] = (desc, bytes(inv), refs)
        return cache[key]

    return setup


def ball(graph, setup, site, root, r, mark=False):
    # A cell becomes indexed the first time its wall is crossed.
    # For each interior wall record the neighbour ID and the index of
    # the reversed entry dart in that neighbour. The cyclic order then
    # determines the rest of the gluing. Translations survive until IDs
    # have been assigned, including crossings to periodic copies.
    D, G = graph
    zero = 0, 0, 0
    new = [(site, zero, root)]
    ids = {(site, zero): (1, root)}
    begin = 0
    for k in range(r):
        end = len(new)
        for i, t, a in new[begin:end]:
            for j, b, w in setup(i, a)[2]:
                u = add(t, w)
                if (j, u) not in ids:
                    ids[j, u] = len(new) + 1, b
                    new.append((j, u, b))
        begin = end
    record = []
    for i, t, a in new:
        desc, _, refs = setup(i, a)
        boundary = []
        for j, b, w in refs:
            u = add(t, w)
            if (j, u) in ids:
                n, k = ids[j, u]
                boundary.append((n, setup(j, k)[1][b]))
            else:
                boundary.append((0, D[j] if mark else 0))
        record.append((desc, tuple(boundary)))
    return tuple(record)


def pair(names, depth, direct):
    graphs = [network(ROOT / (name + ".json.gz")) for name in names]
    print("comparing", *names, flush=True)
    for k, (total, colors) in enumerate(refinement(graphs, depth), 1):
        if k == 1:
            assert not total
        if k == 2 and direct:
            assert not total
            for r, mark in [(1, True), (2, False)]:
                hist = []
                for graph, labels in zip(graphs, colors):
                    setup = layout(graph)
                    table = Counter()
                    for i, row in enumerate(labels):
                        least = min(row)
                        h = min(
                            ball(graph, setup, i, a, r, mark)
                            for a, t in enumerate(row)
                            if t == least
                        )
                        table[h] += 1
                    hist.append(table)
                x, y = hist
                assert x == y and len(x) == 16 and sum(x.values()) == 388
                print(
                    "lifted radius",
                    r,
                    "external neighbour degrees",
                    mark,
                    "type counts",
                    len(x),
                    len(y),
                    "unmatched",
                    sum((x - y).values()),
                    flush=True,
                )
        if k == depth:
            assert total == (6 if direct else 24)


if __name__ == "__main__":
    pair(("base", "sparse"), 2, False)
    pair(("align", "shift"), 3, True)
