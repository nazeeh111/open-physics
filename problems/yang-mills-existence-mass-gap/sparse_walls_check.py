#!/usr/bin/env python3
"""Exact finite checks for Sparse spatial walls in weakly coupled Wilson theory.

No floating-point estimates or numerical field measurements are used. The
small transfer kernels here are algebra tests. Constants in the Wilson and
Gaussian estimates in the paper are obtained analytically.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod


def transpose(a):
    return tuple(zip(*a))


def matmul(a, b):
    return tuple(tuple(sum(x * y for x, y in zip(r, c)) for c in transpose(b))
                 for r in a)


def multiply(kernels):
    it = iter(kernels)
    value = next(it)
    for kernel in it:
        value = matmul(value, kernel)
    return value


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def sign_checks():
    """Explicitly integrate a pair of binary bridges and the sign increments."""
    bonds = (((1, 2), (3, 4)), ((3, 1), (1, 5)), ((6, 3), (2, 1)))
    count = 0
    wrong_weight_detected = False
    for k in range(1, 5):
        for sequence in product(bonds, repeat=k):
            a = multiply(sequence)
            for x, xp, y, yp in product(range(2), repeat=4):
                direct = a[x][y] * a[xp][yp]
                crossed = a[x][yp] * a[xp][y]
                p, q = 0, 0
                naive = 0
                for middle in product(tuple(product(range(2), repeat=2)), repeat=k - 1):
                    path = ((x, xp), *middle, (y, yp))
                    numerator, denominator = 1, 1
                    for i, kernel in enumerate(sequence):
                        u, v = path[i]
                        s, t = path[i + 1]
                        same = kernel[u][s] * kernel[v][t]
                        swap = kernel[u][t] * kernel[v][s]
                        numerator *= same - swap
                        denominator *= same + swap
                    p += numerator
                    q += denominator
                    naive += Q(numerator, denominator)
                assert p == 2 ** (k - 1) * (direct - crossed)
                assert q == 2 ** (k - 1) * (direct + crossed)
                if naive / 4 ** (k - 1) != Q(p, q):
                    wrong_weight_detected = True
                count += 1
    assert wrong_weight_detected
    return count


def replace(kernel):
    total = sum(map(sum, kernel))
    r = tuple(Q(sum(row), total) for row in kernel)
    l = tuple(Q(sum(row), total) for row in transpose(kernel))
    base = tuple(tuple(total * x * y for y in l) for x in r)
    b = min(kernel[i][j] / base[i][j] for i, j in product(range(2), repeat=2))
    new = tuple(tuple(b * x for x in row) for row in base)
    ratio = max(Q(kernel[i][j] * kernel[s][t], kernel[i][t] * kernel[s][j])
                for i, j, s, t in product(range(2), repeat=4))
    for i, j in product(range(2), repeat=2):
        assert kernel[i][j] / ratio**2 <= new[i][j] <= kernel[i][j]
    assert new[0][0] * new[1][1] == new[0][1] * new[1][0]
    return total * b, r, l, new


def cycle_checks():
    """Check a palindromic period on a full and on a reduced slice."""
    for entries in product(range(1, 5), repeat=4):
        replace((entries[:2], entries[2:]))
    data, full, reduced = {}, {}, {}
    for kind in (1, 2):
        for u, v in product(range(2), repeat=2):
            matrix = tuple(tuple(1 + kind * (1 + u + x) * (1 + v + y)
                                 + 3 * int(x == y) + u * y + v * x
                                 for y in range(2)) for x in range(2))
            data[kind, u, v] = (matrix, replace(matrix))
        states = tuple(product(range(2), repeat=2))
        full[kind] = tuple(tuple(data[kind, u, v][0][x][y] for v, y in states)
                           for u, x in states)
        reduced[kind] = tuple(tuple(data[kind, u, v][1][-1][x][y] for v, y in states)
                              for u, x in states)
        assert full[kind] == transpose(full[kind])
        assert reduced[kind] == transpose(reduced[kind])
    f = matmul(full[1], full[2])
    g = matmul(reduced[1], reduced[2])
    delta = sum((x - y)**2 for p, q in zip(f, g) for x, y in zip(p, q))
    assert 0 < delta <= trace(matmul(f, transpose(f))) - trace(matmul(g, transpose(g)))
    count = 0
    for j in (1, 2):
        types = (1, 2, 2, 1) * j
        total = 0
        for labels in product(range(2), repeat=len(types)):
            factors = tuple(data[k, u, v][1]
                            for k, u, v in zip(types, labels, labels[1:] + labels[:1]))
            weight = prod(bz * sum(x * y for x, y in zip(l, factors[(i + 1) % len(types)][1]))
                          for i, (bz, _, l, _) in enumerate(factors))
            assert weight == trace(multiply(v[-1] for v in factors))
            total += weight
            count += 1
        assert total == trace(multiply(reduced[k] for k in types))
    return count


def quat(a, b):
    w, x, y, z = a
    r, i, j, k = b
    return (w*r - x*i - y*j - z*k, w*i + x*r + y*k - z*j,
            w*j - x*k + y*r + z*i, w*k + x*j - y*i + z*r)


def inverse(a):
    return a[0], -a[1], -a[2], -a[3]


def dist2(a, b):
    return 1 - sum(x * y for x, y in zip(a, b))


def gauge_checks():
    """Exact noncommuting SU(2) test of the boundary-preserving interpolation."""
    one = (1, 0, 0, 0)
    small = [(Q(2499, 2501), Q(100, 2501), 0, 0),
             (Q(9999, 10001), 0, Q(200, 10001), 0),
             (Q(6399, 6401), 0, 0, Q(160, 6401))]
    assert quat(small[0], small[1]) != quat(small[1], small[0])

    def power(a, k):
        result = one
        for _ in range(k):
            result = quat(result, a)
        return result

    def transform(g, value, h):
        return quat(quat(g, value), inverse(h))

    def step(v, j):
        return tuple(x + (k == j) for k, x in enumerate(v))

    checked = 0
    for m in (2, 3, 4):
        sites = tuple(product(range(m + 1), repeat=3))
        edges = tuple((x, j) for x in sites for j in range(3) if x[j] != m)

        def root(u):
            return one if 0 in u or m in u else small[sum(u) % len(small)]

        def boundary(x):
            return 0 in x or m in x

        def edge(a, j, index):
            return small[(sum(a) + j + index) % len(small)]

        field = {(x, j): edge(x, j, 0) for x, j in edges}
        other = dict(field)
        for x, j in edges:
            if j and not any(x[k] in (0, m) for k in range(3) if k != j):
                other[x, j] = edge(x, j, 1)
        for y, z in product(range(m + 1), repeat=2):
            p = one
            for i in range(m):
                p = quat(p, field[(i, y, z), 0])
            before = one
            for i in range(m - 1):
                before = quat(before, other[(i, y, z), 0])
            target = quat(inverse(power(root((y, z)), m)), p)
            other[(m - 1, y, z), 0] = quat(inverse(before), target)

        def transport(values, x):
            p = one
            for i in range(x[0]):
                p = quat(p, values[(i, *x[1:]), 0])
            return p

        p = {x: transport(field, x) for x in sites}
        q = {x: transport(other, x) for x in sites}
        b = {x: power(root(x[1:]), x[0]) for x in sites}
        g = {x: quat(inverse(p[x]), quat(b[x], q[x])) for x in sites}
        assert all(g[x] == one for x in sites if boundary(x))

        def framed(values, paths, x, j):
            return transform(paths[x], values[x, j], paths[step(x, j)])

        for x, j in edges:
            y = step(x, j)
            new = transform(g[x], other[x, j], g[y])
            actual = transform(p[x], new, p[y])
            control = transform(b[x], framed(other, q, x, j), b[y])
            assert actual == control
            if not j:
                assert actual == inverse(root(x[1:]))
            if any(x[k] in (0, m) for k in range(3) if k != j):
                assert field[x, j] == other[x, j] == new
            if j and x[0] < m:
                for values, paths in ((field, p), (other, q)):
                    bottom = framed(values, paths, x, j)
                    top = framed(values, paths, step(x, 0), j)
                    u = quat(values[x, 0], values[step(x, 0), j])
                    v = quat(values[x, j], values[y, 0])
                    assert dist2(top, bottom) == dist2(u, v)
            checked += 1
    return checked


def dispersion_checks():
    """Hölder for three PSD transfer factors, including odd periods."""
    factors = (((3, 2), (2, 2)), ((1, 1), (1, 1)), ((1, 2), (2, 7)))
    count = 0
    for n in (3, 4, 5):
        for word in product(factors, repeat=n):
            assert trace(multiply(word)) ** n <= prod(trace(multiply([a] * n)) for a in word)
            count += 1
    return count


if __name__ == "__main__":
    print(f"{sign_checks()} bridge comparisons (negative control passed)")
    print(f"256 rank-one bounds, {cycle_checks()} wall cycles")
    print(f"{gauge_checks()} noncommuting SU(2) edge comparisons")
    print(f"{dispersion_checks()} cyclic Hölder comparisons")

