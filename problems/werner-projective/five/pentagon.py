"""Check the five-column bound with integer arithmetic on a continuous domain."""

import json
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent
S = 1 << 31
ONE = 1 << 48
I = tuple(range(5))
EDGES = tuple(combinations(I, 2))
C = tuple(x for x in product((1, -1), repeat=5) if prod(x) == 1)
D = C + tuple(tuple(s * (i == j) for j in I) for s in (1, -1) for i in I)
REPS = (
    {16: 1, 21: 1},
    {0: 1, 21: 1, 22: 1, 23: 1, 24: 1, 25: 1},
    {0: 1, 12: 1, 23: 2, 24: 2, 25: 2},
    {0: 1, 15: 1, 25: 2},
    {0: 1, 6: 1, 10: 1, 12: 1, 24: 4, 25: 4},
    {0: 1, 6: 1, 10: 1, 13: 1, 24: 2, 25: 2},
    {0: 1, 1: 1, 14: 1, 15: 1},
    {0: 1, 3: 1, 5: 1, 9: 1, 14: 2, 25: 2},
    {0: 1, 1: 1, 2: 1, 4: 1, 8: 1, 15: 3},
)


def need(ok, msg="invalid certificate"):
    if not ok:
        raise ArithmeticError(msg)


def direction(i):
    return (i - 16) % 5


def choices(i):
    if i < 16:
        return tuple(range(6))
    j = direction(i)
    h = int(j == 0)
    return tuple(c for c in C if c[j] == -D[i][j] and c[h] == 1)


OPT = tuple(choices(i) for i in range(len(D)))


def symmetries():
    lookup = {a: j for j, a in enumerate(D)}
    for perm in permutations(I):
        for s in C:
            mapping = tuple(lookup[tuple(a[i] * b for i, b in zip(perm, s))] for a in D)
            yield mapping, perm


@lru_cache(None)
def determinant(rows):
    if not rows:
        return 1
    return sum(
        (-1) ** j * x * determinant(tuple(a[:j] + a[j + 1 :] for a in rows[1:]))
        for j, x in enumerate(rows[0])
        if x
    )


def projected():
    # Force one sign to all positives and select an independent
    # set of r-1 coordinates with no compensating unit normal.
    yield ((16, 1), (21, 1))
    for m in range(6):
        for ids in combinations(range(1, 16), m):
            signs = (0,) + ids
            rows = tuple(C[i][:m] for i in signs)
            w = [
                (-1) ** j * determinant(rows[:j] + rows[j + 1 :]) for j in range(m + 1)
            ]
            if any(x * w[0] <= 0 for x in w):
                continue
            t = gcd(*w)
            q = {i: abs(v) // t for i, v in zip(signs, w)}
            for i in I:
                delta = sum(C[j][i] * q[j] for j in signs)
                if delta:
                    need(i >= m)
                    q[16 + i + 5 * (delta > 0)] = abs(delta)
            yield tuple(sorted(q.items()))


def relations():
    covered = set()
    stabs = [[] for _ in REPS]
    for mapping, perm in symmetries():
        for k, a in enumerate(REPS):
            h = tuple(sorted((mapping[i], w) for i, w in a.items()))
            covered.add(h)
            if h == tuple(a.items()):
                stabs[k].append((mapping, perm))
    need(len(covered) == 477)
    for q in projected():
        need(q in covered, "missing positive dependence")
    for a in REPS:
        need(all(sum(D[i][j] * v for i, v in a.items()) == 0 for j in I))
    return stabs


def images(keys, stab):
    for mapping, perm in stab:
        indexes = []
        for i in keys:
            dest = mapping[i]
            if i < 16:
                rule = (0,) + tuple(1 + perm.index(k) for k in I)
            else:
                j = direction(dest)
                rule = []
                for word in OPT[i]:
                    v = C[mapping[C.index(word)]]
                    if v[int(j == 0)] < 0:
                        v = tuple(y if k == j else -y for k, y in enumerate(v))
                    rule.append(OPT[dest].index(v))
            indexes.append((keys.index(dest), rule))
        yield tuple(indexes)


def cases():
    stabs = relations()
    for k, rel in enumerate(REPS):
        keys = tuple(rel)
        acts = tuple(images(keys, stabs[k]))
        covered = set()
        for a in product(*(range(len(OPT[i])) for i in keys)):
            if a in covered:
                continue
            for act in acts:
                h = [None] * len(keys)
                for u, (j, choices_) in zip(a, act):
                    h[j] = choices_[u]
                covered.add(tuple(h))
            yield k, a
        need(len(covered) == prod(len(OPT[i]) for i in keys))


def inequality(k, a):
    rel = REPS[k]
    b = 0
    v = [0] * 10
    radicals = []
    for (i, weight), t in zip(rel.items(), a, strict=True):
        if i < 16:
            c = C[i]
            for e, (j, h) in enumerate(EDGES):
                v[e] += weight * c[j] * c[h] * (4 * ((t - 1) in (j, h)) - 1)
            if not t:
                b += weight
                continue
            u = tuple(x * (-2 if j + 1 == t else 1) for j, x in enumerate(c))
            b += 9 * weight
            w = 4 * weight
        else:
            c = OPT[i][t]
            u = tuple(x if j != direction(i) else 0 for j, x in enumerate(c))
            for e, (j, h) in enumerate(EDGES):
                v[e] -= weight * u[j] * u[h]
            b += 3 * weight
            w = 2 * weight
        const = sum(x * x for x in u) // 2
        coefs = tuple(u[j] * u[h] for j, h in EDGES)
        radicals.append((w, const, coefs, u))
    return b, v, radicals


def by_triangles(b, v, roots):
    # Decompose one weighted radical into non-overlapping signed pairs
    # of occurrences of the original unit vectors.
    if len(roots) != 1:
        return False
    w, _, _, u = roots[0]
    sums = [0] * 5
    for f, (i, j) in zip(v, EDGES):
        if f == 0:
            continue
        if abs(f) != w or f * u[i] * u[j] >= 0:
            return False
        sums[i] += 1
        sums[j] += 1
    return sums == list(map(abs, u)) and sum(sums) * w == 2 * b


def sylvester(matrix):
    # Symmetric fraction-free elimination.
    a = [x[:] for x in matrix]
    d = 1
    for i in I:
        h = a[i][i]
        need(h > 0, "matrix is not positive definite")
        for j in range(i + 1, 5):
            for k in range(j, 5):
                v, r = divmod(h * a[j][k] - a[i][j] * a[i][k], d)
                need(r == 0)
                a[j][k] = v
        d = h


def ceiling(v, linear, lo, hi):
    # Maximum of S*v*d(x)+linear*x between dyadic endpoints.
    m = S * v // 2 + linear
    z = S * v // 8
    best = max(x * (m * ONE + z * abs(x)) for x in (lo, hi))
    if lo <= 0 <= hi:
        best = max(0, best)
    if z * m <= 0 and z and lo * 2 * abs(z) <= m * ONE <= hi * 2 * abs(z):
        best = max(best, -(-((m * ONE) ** 2) // (4 * abs(z))))
    return -(-best // (ONE**2))


def leaf(b, v, roots, entry, box):
    need(len(entry) == len(roots) + 16)
    it = iter(entry[1:])
    upper = -S * b
    linear = [0] * 10
    for w, c, a, _ in roots:
        p = next(it)
        need(p > 0)
        upper += p * c - (-((S * w) ** 2) // (4 * p))
        for i, u in enumerate(a):
            linear[i] += u * p
    R = [[0] * 5 for _ in I]
    for i in I:
        for j in range(i + 1):
            R[j][i] = R[i][j] = next(it)
        upper += R[i][i]
    sylvester(R)
    for e, (i, j) in enumerate(EDGES):
        upper += ceiling(v[e], linear[e] + 2 * R[i][j], *box[e])
    need(upper < 0, "insufficient scalar margin")
    return upper


def check():
    data = json.loads((ROOT / "pentagon.json").read_bytes())
    counts = [0] * 9
    triangles = leaves = depth = 0
    worst = -(10**60)
    for (k, a), tree in zip(cases(), data, strict=True):
        counts[k] += 1
        b, v, roots = inequality(k, a)
        if tree == []:
            need(by_triangles(b, v, roots), "invalid pair decomposition")
            triangles += 1
            continue
        stack = [([(-ONE, ONE)] * 10, 0)]
        for entry in tree:
            box, h = stack.pop()
            depth = max(h, depth)
            need(entry and all(type(x) is int for x in entry))
            if entry[0] == 0:
                worst = max(worst, leaf(b, v, roots, entry, box))
                leaves += 1
            else:
                e = entry[0] - 1
                need(len(entry) == 1 and 0 <= e < 10)
                l, r = box[e]
                mid = (l + r) // 2
                need(l < mid < r and 2 * mid == l + r)
                for part in ((mid, r), (l, mid)):
                    child = box.copy()
                    child[e] = part
                    stack.append((child, h + 1))
        need(not stack, "incomplete tree")
    print("Five columns. Cases in the nine orbits", counts)
    print("Paired directly", triangles, "box leaves", leaves, "max depth", depth)
    print("Largest scaled upper bound", worst, "in units of 2^-31")
    print("Five-column upper bound sqrt(2) verified.")


if __name__ == "__main__":
    check()
