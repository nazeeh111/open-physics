"""Finite checks of the geometry used to round three-qubit lists."""
import itertools as it


def masks_to_edges(n):
    return list(map(frozenset, it.combinations(range(n), 2)))


def good_link(edges):
    """The disjointness graph must be disconnected if there are two edges."""
    if len(edges) < 2:
        return True
    seen = {edges[0]}
    stack = [edges[0]]
    while stack:
        top = stack.pop()
        for other in edges:
            if not top & other and other not in seen:
                seen.add(other)
                stack.append(other)
    return len(seen) < len(edges)


def opposite_links():
    edges = masks_to_edges(6)
    ok = 0
    for mask in range(1 << len(edges)):
        link = [e for j, e in enumerate(edges) if mask & (1 << j)]
        if not good_link(link):
            continue
        ok += 1
        for a, b in it.combinations(link, 2):
            if a & b:
                continue
            assert any(a & c and b & c for c in link)
            assert all(a & c or b & c for c in link)
    print("Opposite links", ok, "passed of", 1 << len(edges), "masks")


def count_six():
    # Exhaust all 2^20 hypergraphs. Cache each of six link classifiers as
    # a pair of tables on the high and low halves of the incidence bits.
    n = 6
    triples = list(map(frozenset, it.combinations(range(n), 3)))
    links = masks_to_edges(n - 1)
    valid = [good_link([e for i, e in enumerate(links) if m & (1 << i)])
             for m in range(1024)]
    tables = []
    for v in range(n):
        index = [i for i, t in enumerate(triples) if v in t]
        assert all(frozenset((x - (x > v) for x in t if x != v)) == links[j]
                   for j, t in enumerate(triples[i] for i in index))
        lo = [sum(((m >> i) & 1) << j for j, i in enumerate(index) if i < 10)
              for m in range(1024)]
        hi = [sum(((m >> (i - 10)) & 1) << j for j, i in enumerate(index) if i >= 10)
              for m in range(1024)]
        tables.append((lo, hi))
    ok = 0
    histogram = [0] * 21
    for a, b in it.product(range(1024), repeat=2):
        if not all(valid[lo[a] | hi[b]] for lo, hi in tables):
            continue
        selected = [t for i, t in enumerate(triples) if (a | b << 10) & (1 << i)]
        ok += 1
        histogram[len(selected)] += 1
        # Directly check that any two triples with one site in common
        # have a third one intersecting both in two sites.
        for t, u in it.combinations(selected, 2):
            if len(t & u) == 1:
                assert any(len(t & w) == len(u & w) == 2 for w in selected)
    print("Six vertices", ok, "passed of", 1 << len(triples), "masks")
    print("Histogram by selected triple count", histogram)


def distances(graph, root, limit=10**9):
    dist = {root: 0}
    order = [root]
    for node in order:
        if dist[node] == limit:
            continue
        for v in graph[node]:
            if v not in dist:
                dist[v] = dist[node] + 1
                order.append(v)
    return dist


def graph_of(triples, n):
    edges = [set() for _ in range(n)]
    for t in triples:
        for u, v in it.permutations(t, 2):
            edges[u].add(v)
    return edges


def check_paths(triples, n):
    """Use all BFS descendants, including all shortest-path ties."""
    adj = [set() for t in triples]
    for i, j in it.combinations(range(len(triples)), 2):
        if len(triples[i] & triples[j]) == 2:
            adj[i].add(j)
            adj[j].add(i)
    for v in range(n):
        link = [t - {v} for t in triples if v in t]
        assert good_link(link)
    total = 0
    for root in range(len(triples)):
        d = distances(adj, root)
        for f in d:
            if d[f] != 4:
                continue
            pred = {f: None}
            for v in d:
                if v in pred:
                    for u in adj[v]:
                        if d[u] == d[v] + 1:
                            pred[u] = v
            # Use a longest representative and check all endpoints in
            # the fourth-step class against its actual 3-neighborhood.
            target = max(pred, key=lambda u: d[u])
            path = []
            v = target
            while v is not None:
                path.append(v)
                v = pred[v]
            while path[-1] != root:
                v = path[-1]
                path.append(next(u for u in adj[v] if d[u] == d[v] - 1))
            path.reverse()
            assert len(path) == d[target] + 1
            for i in range(len(path)):
                if i + 2 < len(path):
                    assert len(triples[path[i]] & triples[path[i + 2]]) == 1
                if i + 3 < len(path):
                    assert not triples[path[i]] & triples[path[i + 3]]
            near = set(path)
            for k in range(3):
                near |= {v for u in near for v in adj[u]}
                if k == 0:
                    for i in range(2, len(path) - 2):
                        for u in adj[path[i]] | {path[i]}:
                            assert adj[u] <= near
            assert set(pred) <= near
            total += len(pred)
    return total


def cut(triples, n, seed):
    # Short radii stress the cuts on actual finite graphs. The proof's
    # much larger radii are for the full family and are not tested here.
    import random
    rng = random.Random(seed)
    graph = graph_of(triples, n)
    open_set = set(range(n))
    blue = set()
    rounds = {}
    step = 0
    forbidden_total = 0
    while open_set:
        x = rng.choice(sorted(open_set))
        dist = distances(graph, x, 32)
        candidates = []
        avoid = blue | {v for b in blue for v in graph[b]}
        for r in range(16, 33):
            sphere = {v for v in dist if dist[v] == r}
            if len(sphere) > 20 or sphere & avoid:
                forbidden_total += 1
                continue
            candidates.append(r)
        assert candidates
        r = rng.choice(candidates)
        nodes = {v for v in dist if dist[v] <= r} & open_set
        blue |= {v for v in nodes if dist[v] == r}
        for v in nodes:
            rounds[v] = step
        open_set -= nodes
        step += 1
    for u in range(n):
        for v in graph[u]:
            if (u in blue) == (v in blue):
                assert rounds[u] == rounds[v]
    for t in triples:
        assert len({(u in blue, rounds[u]) for u in t}) <= 2
    return step, forbidden_total


def strip(n, periodic, extra):
    triples = [frozenset((i, (i + 1) % n, (i + 2) % n))
               for i in range(n if periodic else n - 2)]
    if extra:
        # Add off-path leaves to each neighboring backbone pair.
        triples += [frozenset((i, (i + 1) % n, n + i))
                    for i in range(n if periodic else n - 1)]
        n *= 2
    return triples, n


def long_test():
    classes = rounds = forbids = 0
    for periodic, extra in it.product(range(2), repeat=2):
        triples, n = strip(105, periodic, extra)
        classes += check_paths(triples, n)
        triples, n = strip(1505, periodic, extra)
        for k in range(5):
            s, f = cut(triples, n, k)
            rounds += s
            forbids += f
    print("Geodesic members", classes, "cuts", rounds, "rejected radii", forbids)


if __name__ == "__main__":
    opposite_links()
    count_six()
    long_test()
