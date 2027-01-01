"""Flag consistency for both link spheres with arbitrary dodecahedral contacts.

All deductions are necessary conditions. The integer edge charges are a
proposal only. The final check verifies them on every surviving transition.
"""
from collections import defaultdict, Counter
from pathlib import Path

if not __debug__:
    raise RuntimeError("This verifier requires assertion-enabled Python")


def pair(a, b):
    return (a, b) if a < b else (b, a)


def isomorphisms(src, dest):
    """All isomorphisms between two graphs given by neighbour sets."""
    def extend(f, remaining):
        if not remaining:
            yield tuple(f[i] for i in range(len(src)))
            return
        i = max(remaining, key=lambda v: len(src[v] & f.keys()))
        for j in set(range(len(dest))) - set(f.values()):
            if len(src[i]) == len(dest[j]) and all(
                    (a in src[i]) == (b in dest[j]) for a, b in f.items()):
                yield from extend({**f, i: j}, remaining - {i})

    yield from extend({}, set(range(len(src))))


def marked_image(mark, g):
    return tuple(sorted(pair(g[i], g[j]) for i, j in mark))


class Sphere:
    def __init__(self, n):
        self.n = n
        self.N = [set() for _ in range(n)]
        for i in range(n-2):
            for j in ((i+1) % (n-2), (i+2) % (n-2), n-2 + i % 2):
                self.N[i].add(j)
                self.N[j].add(i)
        self.poles = {i for i in range(n) if len(self.N[i]) == 6}
        self.group = list(isomorphisms(self.N, self.N))
        assert len(self.group) == {12: 120, 14: 24}[n]
        self.cycles = {}
        for i in range(n):
            for j in self.N[i]:
                for k in self.N[j] & self.N[i]:
                    cycle = [j, k]
                    while len(cycle) < len(self.N[i]):
                        (u,) = (self.N[i] & self.N[cycle[-1]]) - {cycle[-2]}
                        cycle.append(u)
                    assert set(cycle) == self.N[i] and j in self.N[cycle[-1]]
                    self.cycles[i, j, k] = tuple(cycle)
        assert len(self.cycles) == 12*(n-2)

    def markings(self):
        def visit(slots):
            if not slots:
                yield ()
                return
            i = min(slots)
            yield from visit(slots - {i})
            for j in self.N[i] & slots:
                for rest in visit(slots - {i, j}):
                    yield ((i, j), *rest)

        return visit(set(range(self.n)) - self.poles)


class Chart:
    def __init__(self, sphere, mark):
        self.sphere = sphere
        self.n = sphere.n
        self.mark = mark
        self.dodeca = set(range(self.n)) - sphere.poles - {i for t in mark for i in t}
        self.group = [g for g in sphere.group if marked_image(mark, g) == mark]
        self.name = str(self.n) + "-" + "".join(format(i, "x") for t in mark for i in t)
        self.spaced = {i for i in self.dodeca if not self.dodeca & sphere.N[i]}

    def signature(self, flag, reverse):
        i, _, _ = flag
        ring = self.sphere.cycles[flag]
        out = []
        for j, k in zip(ring, ring[1:] + ring[:1]):
            long_x = j in self.sphere.poles
            long_y = pair(i, j) in self.mark
            if reverse:
                long_x, long_y = long_y, long_x
            out.append((j in self.dodeca, long_x, long_y, pair(j, k) in self.mark))
        t = 12 if i in self.dodeca else 14
        return (t, self.n, tuple(out)) if reverse else (self.n, t, tuple(out))


def charts():
    for n in (12, 14):
        sphere = Sphere(n)
        all_marks = set(sphere.markings())
        assert len(all_marks) == {12: 5888, 14: 2631}[n]
        seen = set()
        for mark in sorted(all_marks):
            if mark not in seen:
                seen.update(marked_image(mark, g) for g in sphere.group)
                yield Chart(sphere, mark)
        assert seen == all_marks


def flags(catalog):
    ids, types, triples = {}, [], []
    for x in catalog:
        for triple in sorted(x.sphere.cycles):
            if (x, *triple) in ids:
                continue
            for g in x.group:
                ids[x, *(g[j] for j in triple)] = len(types)
            types.append(x)
            triples.append(triple)
    moves = [[], [], []]
    possible = defaultdict(set)
    for h, (x, t) in enumerate(zip(types, triples)):
        i, j, k = t
        (l,) = (x.sphere.N[i] & x.sphere.N[j]) - {k}
        moves[0].append(ids[x, j, i, k])
        moves[1].append(ids[x, i, k, j])
        moves[2].append(ids[x, i, j, l])
        possible[x.signature(t, True)].add(h)
    for m in moves:
        assert all(m[m[i]] == i for i in range(len(m)))
    rows = [possible[x.signature(t, False)] for x, t in zip(types, triples)]
    return types, triples, moves, rows


def prune(types, moves, initial):
    """Swap 0 is unknown. Swaps 1,2 and the face crossing 3 are known."""
    B, D, L = moves
    U = initial
    counts = []
    while True:
        active = set(types) - {types[h] for h, row in enumerate(U) if not row}
        counts.append(sum(map(len, U)))
        new = []
        # B applied to the possible targets after move 1 then 0.
        sets = {}
        for row in U:
            key = id(row)
            if key not in sets:
                sets[key] = {B[k] for k in row}
        for h, row in enumerate(U):
            if not row or types[h] not in active:
                new.append(frozenset())
                continue
            second, third, braid = U[D[h]], U[L[h]], sets[id(U[B[h]])]
            kept = {k for k in row if types[k] in active and h in U[k]
                    and D[k] in second and L[k] in third
                    and not U[B[k]].isdisjoint(braid)}
            new.append(row if len(row) == len(kept) else kept)
        if all(len(a) == len(b) for a, b in zip(U, new)):
            break
        U = new
    print("Flag states", len(types), "transition counts", counts, flush=True)
    return active, U


def read_charges():
    data = {}
    path = Path(__file__).with_name("charges.txt")
    for line in path.read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        name, *values = line.split()
        assert name not in data
        data[name] = tuple(map(int, values))
    return data


def verify():
    catalog = list(charts())
    assert Counter(x.n for x in catalog) == {12: 79, 14: 146}
    types, triples, moves, initial = flags(catalog)
    live, U = prune(types, moves, initial)
    assert len(live) == 86
    assert sum(map(len, U)) == 77408

    targets = defaultdict(set)
    for h, row in enumerate(U):
        targets[types[h]].update(types[k] for k in row)
    (W,) = [x for x in live if x.n == 14 and len(x.spaced) > 2]
    assert len(W.dodeca) == len(W.spaced) == 4
    (J,) = targets[W] - {W}
    assert J.n == 12 and not J.dodeca
    assert W in targets[W] and W in targets[J]
    assert all(y.n == 14 for y in targets[J])
    assert len(targets[J]) == 2
    print("86 marked link orbits survive. The unique barrel with >2 locally isolated slots is",
          W.name, "and its icosahedral neighbours have type", J.name)

    # Restrict to the component forced by W.
    standard = {h for h, x in enumerate(types) if x in (J, W)}
    A = {}
    for h in standard:
        (k,) = U[h] & standard
        A[h] = (k, *(m[h] for m in moves))
        assert set(A[h]) <= standard
    seen = {min(standard)}
    while True:
        enlarged = seen | {k for h in seen for k in A[h]}
        if enlarged == seen:
            break
        seen = enlarged
    assert seen == standard and len(seen) == 23
    print("The forced component has 23 connected, deterministic flag states")

    # Triangle-free dodecahedral contacts can run only through antipodal pairs.
    chain = [x for x in live if x.n == 12 and x.dodeca and x.spaced == x.dodeca]
    for x in chain:
        i, j = sorted(x.dodeca)
        assert j not in x.sphere.N[i] and not x.sphere.N[i] & x.sphere.N[j]
        assert targets[x].intersection(chain) == {x}
    assert len(chain) == 2
    print("Two antipodal icosahedral markings when no triangle has three icosahedral vertices")

    charges = read_charges()
    assert set(charges) == {x.name for x in live if x != W}
    for x in live - {W}:
        p = charges[x.name]
        assert len(p) == x.n
        assert all(p[i] == p[g[i]] for i in range(x.n) for g in x.group)
        allowance = 24 if x.n == 14 else 83*len(x.dodeca) - 156
        assert sum(p) <= allowance
    used = 0
    for h, row in enumerate(U):
        x = types[h]
        if not row or x == W:
            continue
        i = triples[h][0]
        for k in row:
            y = types[k]
            if y == W:
                continue
            j = triples[k][0]
            assert charges[x.name][i] + charges[y.name][j] >= 0
            used += 1
    print("Integer charges pass on", used, "transitions outside the standard component")


if __name__ == "__main__":
    verify()
