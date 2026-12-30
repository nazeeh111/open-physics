"""Exact checks for the filtered four-dimensional space on the Fano plane.

Run with Python 3.10+ and its standard library. The module treats the four
parameters as indeterminates. No sampled phase is used in a rank bound.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd

BITS = range(128)
POINTS = range(1, 8)
AXES = range(3)
PAIRS = list(permutations(POINTS, 2))
SAMPLES = {6: [1, 5, 9, 13, 25, 27, 28, 29, 30, 31, 61, 125],
           7: [26, 27], 8: [5, 13, 23, 87]}


def check(ok, label):
    if not ok:
        raise ValueError(label)


def support(x):
    return [j for j in POINTS if x & (1 << (j-1))]


def total(x):
    s = 0
    for i in support(x):
        s ^= i
    return s


def shape(x):
    return x.bit_count(), x.bit_count() in (3, 4) and total(x) == 0


def seeds():
    a = {x: 1 for x in BITS if x.bit_count() == 4}
    c = {x: (4 if total(x) == 0 else -1) for x in a}
    a[0] = 5
    # Polynomial variable order a,c,b,d.
    return a, c, {127-x: y for x, y in a.items()}, {127-x: y for x, y in c.items()}


def group():
    for i, j, k in permutations(POINTS, 3):
        if i ^ j != k:
            yield (0, i, j, i ^ j, k, i ^ k, j ^ k, i ^ j ^ k)


def permute(g, x):
    return sum(1 << (g[i]-1) for i in support(x))


def flags():
    f = {i: (i == 1)-(i == 2) for i in POINTS}
    g, h = Counter(), Counter()
    for i, j in [(1, 2), (2, 4), (4, 1)]:
        g[j, i ^ j] = g[i ^ j, j] = 1
        g[i, i ^ j] = g[i ^ j, i] = -1
    for i, j in [(1, 2), (2, 3), (3, 1)]:
        h[i, j], h[j, i] = 1, -1
    return f, g, h


def probes():
    f, g, h = flags()

    def two(coeff, r, s):
        return [(v, ((i, r), (j, s))) for i, j in PAIRS if (v := coeff(i, j))]

    single = lambda weights, r: [(v, ((i, r),)) for i, v in weights.items() if v]
    sym = list(combinations_with_replacement(AXES, 2))
    skew = list(combinations(AXES, 2))
    constant = dict.fromkeys(POINTS, 1)
    return {
        1: [[(1, ())]] + [single(constant, r) for r in AXES]
           + [two(lambda i, j: 1, r, s) for r, s in sym],
        6: [single(f, r) for r in AXES]
           + [two(lambda i, j: f[i], r, s) for r, s in product(AXES, repeat=2)]
           + [two(lambda i, j: f[i ^ j], r, s) for r, s in sym],
        7: [two(lambda i, j: h[i, j], r, s) for r, s in skew],
        8: [two(lambda i, j: g[i, j], r, s) for r, s in sym]
           + [two(lambda i, j: g[i, i ^ j]-g[j, i ^ j], r, s) for r, s in skew]}


def act(probe, v):
    # The three real operators are Z, |1><0| and |0><1|.
    y = Counter()
    for scale, sites in probe:
        for x, u in v.items():
            j, t = x, scale*u
            for i, axis in sites:
                bit = 1 << (i-1)
                if axis == 0:
                    if j & bit:
                        t = -t
                elif bool(j & bit) == (axis == 2):
                    j ^= bit
                else:
                    t = 0
                    break
            y[j] += t
    return {x: t for x, t in y.items() if t}


def normalize(v):
    d = gcd(*v.values())
    return {i: a//d for i, a in v.items()} if d > 1 else v


class Space:
    """Rational span via primitive integer elimination. Each pivot is nonzero."""

    def __init__(self):
        self.pivots = {}

    def reduce(self, v):
        v = dict(v)
        while v and max(v) in self.pivots:
            i = max(v)
            w = self.pivots[i]
            a, b = w[i], -v[i]
            g = gcd(a, b)
            a, b = a//g, b//g
            if a != 1:
                v = {k: a*p for k, p in v.items()}
            for k, p in w.items():
                z = v.get(k, 0)+b*p
                if z:
                    v[k] = z
                else:
                    v.pop(k, None)
            if a != 1:
                v = normalize(v)
        return v

    def add(self, v):
        v = self.reduce(v)
        if v:
            self.pivots[max(v)] = normalize(v)
        return bool(v)

    def __len__(self):
        return len(self.pivots)


def small_facts():
    a, c, b, d = seeds()
    for j, col in enumerate((a, c, b, d)):
        for i, row in enumerate((a, c, b, d)):
            scalar = sum(u*col.get(x, 0) for x, u in row.items())
            check(scalar == (60 if j % 2 == 0 else 140)*(i == j), "norms")
        check({x.bit_count() % 4 for x in col} == {3*(j//2)}, "phase")
        for y in BITS:
            s = sum(w*(-1)**((x & y).bit_count()) for x, w in col.items())
            first, last = (a, b) if j % 2 == 0 else (c, d)
            check(s == 8*(first.get(y, 0)+(-1)**(j//2)*last.get(y, 0)), "Hadamard")
            w = 0
            for i, k in combinations(range(7), 2):
                mask = (1 << i) | (1 << k)
                x = y ^ mask if (y & mask).bit_count() == 1 else y
                w += col.get(x, 0)
            check(w == (21 if j % 2 == 0 else 6)*col.get(y, 0), "swap sum")
    for u in (c, d):
        for op in probes()[1][:4]:
            z = Space()
            z.add(c)
            z.add(d)
            check(not z.reduce(act(op, u)), "collective action on the two Q vectors")
    check(len(list(group())) == 168, "group order")
    shapes = set(map(shape, BITS))
    check(len(shapes) == 10, "orbits")
    for key in shapes:
        cells = {x for x in BITS if shape(x) == key}
        check({permute(g, min(cells)) for g in group()} == cells, "orbit support")
    print("Norms, collective actions, 168 permutations and 10 orbits verified.", flush=True)


def orbit_blocks():
    fam, ops = seeds(), probes()
    blocks = {}
    image = Space()
    for label, picks in SAMPLES.items():
        columns = [[act(op, seed) for seed in fam] for op in ops[label]]
        subspace = Space()
        generators = []
        for col in columns:
            for v in col:
                totals = Counter()
                for i, y in v.items():
                    totals[shape(i)] += y
                check(not any(totals.values()), "projection to invariants")
                if subspace.add(v):
                    generators.append(v)
        check(len(subspace) == len(picks), "coefficient span")
        blocks[label] = [[[v.get(i, 0) for v in col] for col in columns] for i in picks]
        # We only need enough group translates to reach the target dimension.
        target = len(image)+label*len(picks)
        for g in group():
            pi = [permute(g, x) for x in BITS]
            for v in generators:
                image.add({pi[j]: w for j, w in v.items()})
            if len(image) >= target:
                break
        check(len(image) == target, "independent translates")
        print("block", label, "shape", len(picks), len(columns),
              "accumulated translations", len(image), flush=True)
    check(len(image) == 118, "complement")
    return blocks


def monomials(d, n=4):
    if n == 1:
        yield (d,)
    else:
        for i in range(d+1):
            for tail in monomials(d-i, n-1):
                yield i, *tail


def multiply_columns(A, multipliers, degrees, rank):
    cols = []
    for col in zip(*A, strict=True):
        nz = [(i, degrees[k], x) for i, row in enumerate(col)
              for k, x in enumerate(row) if x]
        for m in multipliers:
            cols.append({(i, tuple(a+b for a, b in zip(m, e, strict=True))): v
                         for i, e, v in nz})
    space = Space()
    for v in sorted(cols, key=len):
        space.add(v)
    check(len(space) == rank, "polynomial lift rank")
    print("lift", len(cols), "columns, rank", len(space), flush=True)
    return space


def require_multiple(space, size, poly):
    for j in range(size):
        v = {(j, e): c for e, c in poly.items()}
        check(not space.reduce(v), "nonzero polynomial residual")


def polynomial_tests(blocks):
    unit = list(reversed(list(monomials(1))))
    check(unit == [tuple(int(i == j) for i in range(4)) for j in range(4)], "variables")
    # A_7 has the elementary minors from c^2 and d^2.
    check(blocks[7] == [[[0, 0, 0, 0], [0, -10, 0, 0], [0, 0, 0, -5]],
                        [[0, 0, 0, -10], [0, 0, 0, 0], [0, -5, 0, 0]]], "A7")
    eight = multiply_columns(blocks[8], list(monomials(3)), unit, 140)
    check(len(eight) == 4*len(list(monomials(4))), "surjective degree four")
    six = multiply_columns(blocks[6], list(monomials(5)), unit, 940)
    require_multiple(six, 12, {(3, 0, 0, 3): 1, (2, 1, 1, 2): -3,
                               (1, 2, 2, 1): 3, (0, 3, 3, 0): -1})
    # a,c,b,d = 1,t,u,ut. Here the exponent pair is in order u,t.
    aligned = multiply_columns(blocks[6], list(product(range(6), range(4))),
                               [(0, 0), (0, 1), (1, 0), (1, 1)], 382)
    require_multiple(aligned, 12, {(0, 1): 1, (0, 2): -2, (0, 3): 1})
    require_multiple(aligned, 12, {(5, 1): 1, (1, 1): -1})
    print("All 36 coordinate residuals vanish.", flush=True)


def determinant(A):
    a = [list(row) for row in A]
    scale, sign = 1, 1
    for i in range(len(a)-1):
        j = next((j for j in range(i, len(a)) if a[j][i]), None)
        if j is None:
            return 0
        if j != i:
            a[i], a[j] = a[j], a[i]
            sign = -sign
        for j in range(i+1, len(a)):
            for k in range(i+1, len(a)):
                value = a[i][i]*a[j][k]-a[i][k]*a[j][i]
                q, r = divmod(value, scale)
                check(not r, "inexact division")
                a[j][k] = q
        scale = a[i][i]
    return sign*a[-1][-1]


def symmetric_seeds():
    a, _, b, _ = seeds()
    ops = probes()[1]
    for t in range(9):
        v = dict(a)
        v.update({x: t*w for x, w in b.items()})
        M = [act(op, v) for op in ops]
        T = [[col.get((1 << j)-1, 0) for col in M] for j in range(8)]
        check(determinant([r[:8] for r in T]) == 8064000000*t*t*(1-t**4),
              "symmetric minor")
        if not t:
            check(determinant([[r[c] for c in (0, 1, 2, 3, 5, 7, 9)] for r in T[:7]]),
                  "axis minor")
    print("Symmetric determinant by degree-eight interpolation and axis minor verified.")


def endpoint():
    a, c, _, _ = seeds()
    v = {x: 1 for x in a if a[x]+c.get(x, 0) == 5}
    check(len(v) == 8 and all(a[x]+c.get(x, 0) == 5*v.get(x, 0) for x in a),
          "simplex support")
    space = Space()
    T = {127-x for x in v}
    for k in (0, 1, 2):
        for J in combinations(POINTS, k):
            for w in product(AXES, repeat=k):
                out = act([(1, tuple(zip(J, w)))], v)
                check(not T.intersection(out), "opposite support")
                space.add(out)
    check(len(space) == 120, "endpoint rank")
    for a, b in product(T, repeat=2):
        check(8-2*(a ^ b).bit_count() == 8*(a == b), "simplex selectors")
    print("Endpoint rank 120 and eight selectors verified.")


def main():
    small_facts()
    A = orbit_blocks()
    polynomial_tests(A)
    symmetric_seeds()
    endpoint()


if __name__ == "__main__":
    main()
