"""Bound the cyclic field mismatch along all 92 triple curves.

Uses dual.py for the face polynomials and the reference incidences. Curve
samples only provide centers for derivative bounds, including between nodes.
"""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from math import isqrt

import dual as d
from dual import c

K = 10**12
STEPS = 256
RADIUS = F(1, 10000)


def upper_root(r):
    return F(1 + isqrt(r * K * K // 1), K) if r else F()


def norm_ceil(v):
    return isqrt(c.dot(v, v)) + 1


def evaluator(f, N, a, rect, scale):
    U, V, W = d.fields(f, N, a, rect)
    b = c.cross(N, a)
    A, B, L = c.dot(a, a), c.dot(b, b), c.dot(N, N)

    def square(P, k):
        g = d.diff(P, k)
        return d.times(g, g)

    G = d.plus((L, square(U, 0)), (L * L, square(U, 1)), (1, square(V, 0)), (L, square(V, 1)))
    gradient = upper_root(d.bernstein(G, rect, L * d.D**2)[1])

    # Prove the fast scalar evaluation equals A times the x derivative of W.
    S = d.plus((L, d.times(U, U)), (1, d.times(V, V)))
    Q = B * d.D**2
    alpha = F(isqrt(10**32 // L), 10**16)
    R, u, k = F(1, 16), F(1, 80), F(3, 64)
    h = [
        F(1),
        -F(1, 2) - k * R * u * u,
        -F(1, 8) + k * (2 * R * u + u * u),
        -F(1, 16) - k * (R + 2 * u),
    ]
    assert sum(i * abs(v) * R ** (i - 1) for i, v in enumerate(h) if i) <= 1
    poly = {}
    for coefficient in reversed(h):
        poly = d.plus((coefficient, {(0, 0): 1}), (F(1, Q), d.times(S, poly)))
    assert not d.plus((A, d.diff(W, 0)), (-alpha, poly))
    X, Y = d.homogeneous(U, scale, 8), d.homogeneous(V, scale, 8)
    den = scale**8 * d.D

    @cache
    def sample(x, y):
        v, w = X(x, y), Y(x, y)
        s = F(L * v * v + w * w, B * den**2)
        assert 0 <= s <= R
        z = alpha * (h[0] + s * (h[1] + s * (h[2] + s * h[3])))
        return tuple(
            K * (F(i * v, A * den) + F(j * w, B * den) + l * z) // 1 for i, j, l in zip(a, b, N)
        )

    return sample, F(9, 8) * gradient


def all_edges(p, n, q, entries):
    # A signed incidence of an oriented face with a canonically oriented edge.
    projection = {}
    for f, a, rect in d.SPECS:
        z = entries[f][0]
        for g in c.GROUP:
            t = c.move(g, z)
            for rev, side in enumerate([t, c.reverse(t)]):
                projection.setdefault(side[:2], (f, g, rev))
    shapes = {}
    for z, _, C in entries:
        edge = [C[0, p * n - i, i] for i in range(p * n + 1)]
        for g in c.GROUP:
            t = c.move(g, z)
            Y = [c.ortho(g, v) for v in edge]
            if c.sign(*g[:2]) < 0:
                Y.reverse()
            assert shapes.setdefault(t, Y) == Y
            Z = [c.sub(v, tuple(h * q // 2 for h in t[1])) for v in reversed(Y)]
            assert shapes.setdefault(c.reverse(t), Z) == Z
    assert set(shapes) == set(c.skeleton())
    groups = defaultdict(list)
    controls = {}
    for tag, Y in shapes.items():
        if tag[:2] > c.reverse(tag)[:2]:
            continue
        x, N, left, right = tag

        def lift(site):
            return tuple(s + t for s, t in zip(x, site))

        a, b = tuple(map(lift, left)), tuple(map(lift, right))
        base = tuple(4 * (v // 4) for v in min(a + b))
        sign = 1 if a < b else -1
        key = tuple(tuple(c.sub(v, base) for v in T) for T in sorted([a, b]))
        Z = [tuple(r + (u - w) * q // 2 for r, u, w in zip(v, x, base)) for v in Y[::sign]]
        assert controls.setdefault(key, Z) == Z
        f, g, rev = projection[tag[:2]]
        perm, signs, _ = g

        def inverse(v):
            row = [0] * 3
            for i in range(3):
                row[perm[i]] = signs[i] * (v[i] - rev * N[i] * q // 2)
            return tuple(row)

        C = list(map(inverse, Y[::sign]))
        groups[key].append((f, g, sign * (-1) ** rev, C))
    assert len(groups) == 92 and all(len(G) == 3 for G in groups.values())
    return [(controls[key], G) for key, G in groups.items()]


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    p, n, q, entries = c.build(d.HERE / "graded66.json")
    table = {}
    for f, a, rect in d.SPECS:
        N = entries[f][0][1]
        sample, lip = evaluator(f, N, a, rect, q * STEPS**p)
        table[f] = sample, lip, a, c.cross(N, a), rect
    grid = [B for B, _ in d.curves(p, STEPS)]
    total = bound = maximum = longest = F()

    @cache
    def values(f, C):
        sample, _, a, b, rect = table[f]
        X, Y = [[c.dot(v, axis) for v in C] for axis in (a, b)]
        for axis, V, low, high in ((a, X, *rect[:2]), (b, Y, *rect[2:])):
            pad = RADIUS * q * sum(map(abs, axis))
            assert low * q < 100 * (min(V) - pad) and 100 * (max(V) + pad) < high * q
        return [sample(c.dot(B, X), c.dot(B, Y)) for B in grid]

    for edge, G in all_edges(p, n, q, entries):
        length = F()
        error = F()
        lip = sum(table[f][1] for f, _, _, _ in G)
        for start in range(0, p * n, p):
            T = edge[start : start + p + 1]
            steps = [norm_ceil(c.sub(v, w)) for v, w in zip(T, T[1:])]
            length += F(sum(steps), q)
            speed = F(p * max(steps), q)
            arrays = [(g, s, values(f, tuple(C[start : start + p + 1]))) for f, g, s, C in G]
            worst = 0
            for i in range(STEPS + 1):
                triple = [[s * x for x in c.ortho(g, Z[i])] for g, s, Z in arrays]
                worst = max(worst, norm_ceil(tuple(map(sum, zip(*triple)))))
            error = max(error, F(worst + 6, K) + lip * (RADIUS + speed / (2 * STEPS)))
        maximum = max(maximum, error)
        longest = max(longest, length)
        total += length
        bound += error * length

    def up(t):
        return -(-t * 10**9 // 1)

    print("grid intervals", STEPS, "allowed displacement", RADIUS)
    print("ceilings x 10^9, longest and total length", up(longest), up(total))
    print("ceilings x 10^9, largest imbalance and weighted sum", up(maximum), up(bound))
    assert longest < 1 and 60 * F(5, 4) * RADIUS < 1
    loss = F(5, 16) * RADIUS * bound
    lower = F(52883389, 10**7) - loss
    print("mean full area after moving junctions, lower bound x 10^12", lower * 10**12 // 1)
    assert lower > F(5288331, 1000000)


if __name__ == "__main__":
    main()
