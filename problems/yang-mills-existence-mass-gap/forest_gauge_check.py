#!/usr/bin/env python3
"""Independent finite tests of Rectangular Wilson loops and the neutral spectrum.

No random sampling. The S3 example tests noncommuting transports in the forest
calculation, not the connectedness or Haar disintegration of the Lie groups.
Uses Python 3.10 or later and its standard library.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product

# Standard S3 representation in the basis e1-e3, e2-e3. The representation
# preserves a nondiagonal metric. Use inverses instead of transposes.
PERM = tuple(permutations(range(3)))
ONE = (1, 0, 0, 1)
ZERO = (0, 0, 0, 0)


def rep(p):
    return tuple(int(p[j] == i)-int(p[2] == i) for i in range(2) for j in range(2))


def mul(a, b):
    return (a[0]*b[0]+a[1]*b[2], a[0]*b[1]+a[1]*b[3],
            a[2]*b[0]+a[3]*b[2], a[2]*b[1]+a[3]*b[3])


def inverse(a):
    det = a[0]*a[3]-a[1]*a[2]
    assert abs(det) == 1
    return tuple(det*x for x in (a[3], -a[1], -a[2], a[0]))


G = tuple(rep(p) for p in PERM)
assert len(set(G)) == 6
assert all(mul(a, inverse(a)) == ONE for a in G)
assert any(mul(a, b) != mul(b, a) for a, b in product(G, repeat=2))


def paid_path(edges, u, source, target):
    """Independent undirected search, not paths to the sink."""
    stack = [(source, {source}, ONE)]
    while stack:
        x, seen, a = stack.pop()
        if x == target:
            return a, len(seen)-1
        for i, j in edges:
            if i == x and j not in seen:
                stack.append((j, seen | {j}, mul(a, u[i, j])))
            if j == x and i not in seen:
                stack.append((i, seen | {i}, mul(a, inverse(u[i, j]))))
    return None, None


def density(u, v, i, j, d):
    # k=1/2 + 3 delta_I, so its nontrivial matrix multiplier is 1/2.
    return 7 if mul(u[i, j], d[j]) == mul(d[i], v[i, j]) else 1


def integrated(fields, u, v, edges, sa, sb, x):
    z, mat = 0, [0]*4
    for d in fields:
        w = 1
        for i, j in edges:
            w *= density(u, v, i, j, d)
        z += w
        y = mul(d[sa], mul(x, inverse(d[sb])))
        for k in range(4):
            mat[k] += w*y[k]
    den = len(fields)*2**len(edges)
    return Q(z, den), tuple(Q(t, den) for t in mat)


def interface():
    fields = tuple(product(G, repeat=4))
    all_edges = ((0, 1), (0, 2), (1, 3), (2, 3))
    u = dict(zip(all_edges, (G[1], G[4], G[2], G[3])))
    v = dict(zip(all_edges, (G[4], G[2], G[1], G[5])))
    # All partial directed forests in a two by two interface.
    choices = tuple(product([None, (0, 1), (0, 2)], [None, (1, 3)], [None, (2, 3)]))
    tests, conn, switched, nonzero = 0, 0, 0, 0
    for selection in choices:
        edges = [t for t in selection if t]
        for sa, sb in permutations(range(4), 2):
            a, k = paid_path(edges, u, sa, sb)
            b, _ = paid_path(edges, v, sa, sb)
            for x in [(1, 2, -1, 3), (2, 0, 3, 1)]:
                z, y = integrated(fields, u, v, edges, sa, sb, x)
                assert z == 1
                want = ZERO
                if a is not None:
                    conn += 1
                    p = mul(inverse(b), x)
                    weight = Q(p[0]+p[3], 2**(k+1))
                    want = tuple(t*weight for t in a)
                    switched += (want != tuple(t*weight for t in inverse(a)))
                    nonzero += (want != ZERO)
                assert y == want, (edges, a, b, x, y, want)
                tests += 1
    assert nonzero and switched and conn < tests
    ident = {t: ONE for t in all_edges}
    z, _ = integrated(fields, ident, ident, all_edges, 0, 3, ONE)
    assert z == 1+Q(5, 16)
    print("Forest kernel", tests, "connected", conn, "reversal detected", switched,
          "cycle integral", z)


def steps(start, i, length):
    return [(tuple(x+(k if t == i else 0) for t, x in enumerate(start)), i)
            for k in range(length)]


def rectangle(origin, i, j, r, l):
    a = tuple(x+(r if k == i else 0) for k, x in enumerate(origin))
    b = tuple(x+(l if k == j else 0) for k, x in enumerate(origin))
    # Store the lower origin even for inverses.
    return steps(origin, i, r)+steps(origin, j, l)+steps(a, j, l)+steps(b, i, r)


def counts(words):
    return [max(Counter(t[k:] for t, j in words if j == k).values(), default=0)
            for k in range(4)]


def eliminate(words, k, seed):
    out = [(t, j) for t, j in words if j != k]
    for x, j in words:
        if j != k:
            continue
        # Deterministic increasing paths shared by the adjacent two slices.
        for offset in (0, 1):
            y = list(x)
            y[k] += offset
            for _ in range(19):
                available = [i for i in range(k) if y[i] < 5]
                if not available:
                    break
                h = sum((i+1)*y[i] for i in range(k))+sum(y[k+1:])+x[k]+seed
                i = available[h % len(available)]
                out.append((tuple(y), i))
                y[i] += 1
    assert all(i < k for _, i in out)
    return out


def row_count():
    cases, largest = 0, 0
    rects = [rectangle(p, i, j, r, 4-r)
             for p in [(0, 0, 0, 0), (1, 0, -1, 0)]
             for i, j in combinations(range(4), 2) for r in (1, 2, 3)]
    for s, a in enumerate(rects):
        for t, b in enumerate(rects):
            u = a+b
            c = counts(u)
            assert max(c) <= 4
            for k in (3, 2):
                v = eliminate(u, k, s+2*t+k)
                d = counts(v)
                assert all(d[i] <= c[i]+2*c[k] for i in range(k))
                c, u = d, v
            assert c[1] <= 36
            largest = max(largest, c[1])
            cases += 1
    print("Rectangle loads", cases, "largest final row count", largest)


def scalar():
    cases = 0
    for m in range(1, 40):
        for l in range(11):
            for j in range(14):
                u = Q(j, 13)
                assert u**m*(1-u**l) <= Q(2*l, m)*u**(m//2)
                cases += 1
    # Three eigenvalues, normalized positive weights. Compare two successive
    # moments, the Jensen lower bound and the integrated score residual.
    count = 0
    for xs in product((Q(1, 13), Q(1, 2), Q(12, 13)), repeat=3):
        weights = (Q(1, 7), Q(2, 7), Q(4, 7))
        vals = [sum(w*x**l for w, x in zip(weights, xs)) for l in range(14)]
        assert all(vals[1]**l <= vals[l] <= max(xs)**l for l in range(1, 14))
        assert all(vals[l]**2 <= vals[l+1]*vals[l-1] for l in range(1, 13))
        for x, y, z in permutations(xs):
            if z*z <= x*y:
                assert x+y-2*z <= 2*(1-z)
                count += 1
    print("Power differences", cases, "score bounds", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization")
    interface()
    row_count()
    scalar()
