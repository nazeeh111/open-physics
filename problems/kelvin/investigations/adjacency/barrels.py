"""Exact local checks for the pure barrel theorem. Python 3, standard library.

All link vertices are labelled. No group quotient is taken on edge or triangle
assignments. An edge tuple (x,i,y,I,f) identifies the two descriptions of a
directed edge. The map f sends its common neighbours from chart x to chart y.
"""

from collections import Counter, defaultdict
from itertools import product

if not __debug__:
    raise RuntimeError("This verifier requires assertion-enabled Python")

RING, V, POLES = range(12), range(14), {12, 13}
N = {i: set() for i in V}
for i in RING:
    for j in [(i + 1) % 12, (i + 2) % 12, 12 + i % 2]:
        N[i].add(j)
        N[j].add(i)


def pair(a, b):
    return (a, b) if a < b else (b, a)


def cycle(i, a=None, b=None):
    if a is None:
        a = min(N[i])
    if b is None:
        b = min(N[i] & N[a])
    seq = [a, b]
    while len(seq) < len(N[i]):
        (j,) = (N[seq[-1]] & N[i]) - {seq[-2]}
        seq.append(j)
    assert seq[0] in N[seq[-1]] and set(seq) == N[i]
    return tuple(seq)


def matchings(vertices):
    if not vertices:
        yield ()
        return
    i = min(vertices)
    for j in sorted(N[i] & vertices):
        for rest in matchings(vertices - {i, j}):
            yield ((i, j), *rest)


def motion(k, direction):
    return tuple((k + direction*i) % 12 for i in RING) + (12 + k % 2, 13 - k % 2)


GROUP = [motion(k, sign) for k in RING for sign in (1, -1)]
assert all({g[j] for j in N[i]} == N[g[i]] for g in GROUP for i in V)


def image(m, g):
    return tuple(sorted(pair(g[a], g[b]) for a, b in m))


def canonical(m):
    return min(image(m, g) for g in GROUP)


def template(a, b):
    def block(i, bit):
        return ((i, i + 1 + bit), (i + 2 - bit, i + 3))

    return tuple(sorted(((0, 1), (6, 7)) + block(8, a) + block(2, b)))


# The two extra orbits receive the names D and E.
def prototypes():
    marks = list(matchings(set(RING)))
    reps = sorted({canonical(m) for m in marks})
    assert (len(marks), len(reps)) == (36, 5)
    labels = {canonical(template(0, 0)): "P", canonical(template(1, 0)): "Q",
              canonical(template(1, 1)): "R"}
    extras = iter("DE")
    return {labels[m] if m in labels else next(extras): m for m in reps}


M = prototypes()


def candidates():
    """Loop over all cycle isomorphisms at both ends of an edge."""
    for x, y in product(M, repeat=2):
        for i, I in product(V, repeat=2):
            if len(N[i]) != len(N[I]):
                continue
            A = cycle(i)
            for J in N[I]:
                for K in N[I] & N[J]:
                    f = dict(zip(A, cycle(I, J, K)))
                    if any(((j in POLES) != (pair(I, f[j]) in M[y])) or
                           ((f[j] in POLES) != (pair(i, j) in M[x])) for j in A):
                        continue
                    if any((pair(j, k) in M[x]) != (pair(f[j], f[k]) in M[y])
                           for j, k in zip(A, A[1:] + A[:1])):
                        continue
                    yield x, i, y, I, tuple(f.get(j, -1) for j in V)


def index(edges):
    by_start, by_ends = defaultdict(list), defaultdict(list)
    for e in edges:
        by_start[e[:2]].append(e)
        by_ends[e[:4]].append(e)
    return by_start, by_ends


def reverse(e):
    x, i, y, I, f = e
    return y, I, x, i, tuple(f.index(j) if j in f else -1 for j in V)


def triangles(e, j, by_start, by_ends):
    """The third chart must agree on the two incident tetrahedra."""
    x, i, y, I, f = e
    for t in by_start[x, j]:
        _, _, z, J, g = t
        for u in by_ends[y, f[j], z, g[i]]:
            r = u[-1]
            if r[I] == J and all(r[f[a]] == g[a] for a in N[i] & N[j]):
                yield t, u


def survivors():
    edges = set(candidates())
    sizes = []
    while True:
        sizes.append(len(edges))
        by_start, by_ends = index(edges)
        live = {x for x in M if all(by_start[x, i] for i in V)}
        kept = {e for e in edges if e[0] in live and e[2] in live and reverse(e) in edges
                and all(next(triangles(e, j, by_start, by_ends), None) for j in N[e[1]])}
        if kept == edges:
            assert sizes == [888, 436, 388, 380]
            assert Counter(e[0] for e in edges) == {"P": 216, "Q": 92, "R": 72}
            print("36 matchings in 5 orbits. Edge counts", sizes)
            return edges, by_start, by_ends
        edges = kept


# In the fixed frame h is the height increment and L the plane displacement.
H = (0, 0, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, 0, 0)
L = ((2, -2), (0, -2), (1, -1), (-1, -1), (1, 1), (-1, 1), (0, 2),
     (-2, 2), (0, 1), (-2, 1), (2, -1), (0, -1), (2, 0), (-2, 0))


def neg(p):
    return tuple(-a for a in p)


def charts():
    out = {x: defaultdict(list) for x in "PQR"}
    for x in out:
        for g in GROUP:
            for a, b in product((0, 1), repeat=2):
                if image(M[x], g) == template(a, b):
                    h = tuple(H[g[i]] for i in V)
                    out[x][h].append((a, b, tuple(L[g[i]] for i in V)))
        for h, entries in out[x].items():
            (a, b, v), (c, d, w) = entries
            assert neg(h) in out[x] and (a, b) == (c, d)
            assert all(w[i] == neg(v[i]) for i in V)
    assert [len(out[x]) for x in "PQR"] == [6, 2, 2]
    return out


C = charts()


def agrees(e, h, u):
    _, i, _, I, f = e
    return h[i] == -u[I] and all(u[f[j]] == h[j] - h[i] for j in N[i])


def upper_to_lower(bit, p):
    x, y = p
    return (x + y, y) if bit == 0 else (y, x + y)


def minus(p, q):
    return p[0] - q[0], p[1] - q[1]


def coordinate_test(e, h, u):
    x, i, y, I, f = e
    if h[i] < 0:
        return  # reverse(e) is also tested
    a, b, v = C[x][h][0]
    c, d, _ = C[y][u][0]
    if h[i] == 0:
        assert (a, b) == (c, d)
    else:
        assert b == c

    def convert(p):
        return p if h[i] == 0 else upper_to_lower(b, p)

    assert sum(convert(w[I]) == neg(v[i]) and
               all(convert(w[f[j]]) == minus(v[j], v[i]) for j in N[i])
               for _, _, w in C[y][u]) == 1


def check():
    edges, by_start, by_ends = survivors()
    counts = Counter()
    # For each edge, store the partial map between oriented height choices.
    target = {}
    for e in edges:
        x, i, y, I, f = e
        target[e] = {}
        for h in C[x]:
            good = [u for u in C[y] if agrees(e, h, u)]
            assert len(good) == 1 or (not good and x == "P" and y != "P")
            for u in good:
                if x != "P" and not h[i]:
                    assert y == x
                coordinate_test(e, h, u)
                target[e][h] = u
                counts["transfers"] += 1
            for u in C[y]:
                if h[i] and u[I] and u not in good and neg(u) not in good:
                    assert any(h[j] == u[f[j]] == 0 for j in N[i])
                    counts["overlaps"] += 1

    for e in edges:
        for j in N[e[1]]:
            for t, r in triangles(e, j, by_start, by_ends):
                counts["triangles"] += 1
                for h, u in target[e].items():
                    if h in target[t]:
                        assert target[r][u] == target[t][h]
                        counts["extensions"] += 1
    assert counts == dict(transfers=1432, overlaps=1536, triangles=17568, extensions=76608)
    print("Local laws", dict(sorted(counts.items())))


if __name__ == "__main__":
    check()
