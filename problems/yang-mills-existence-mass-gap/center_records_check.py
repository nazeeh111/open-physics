#!/usr/bin/env python3
"""Exact algebra controls for Local loop data and electric flux sectors."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def adjoint_frame():
    """Rank of explicit rational SO(3) matrices from SU(2) quaternions."""
    def rotation(q):
        w, x, y, z = q
        norm = w*w + x*x + y*y + z*z
        raw = (w*w+x*x-y*y-z*z, 2*x*y-2*w*z, 2*x*z+2*w*y,
               2*x*y+2*w*z, w*w+y*y-x*x-z*z, 2*y*z-2*w*x,
               2*x*z-2*w*y, 2*y*z+2*w*x, w*w+z*z-x*x-y*y)
        return [Q(t, norm) for t in raw]

    inputs = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0),
              (0, 3, 4, 0), (0, 3, 0, 4), (0, 0, 3, 4),
              (3, 4, 0, 0), (3, 0, 4, 0), (3, 0, 0, 4)]
    rows = [rotation(q) for q in inputs]
    for row, q in zip(rows, inputs):
        assert row == rotation(tuple(-t for t in q))
        for i, j in product(range(3), repeat=2):
            assert sum(row[3*i+k] * row[3*j+k] for k in range(3)) == int(i == j)
    determinant = Q(1)
    for j in range(len(rows)):
        i = next(i for i in range(j, len(rows)) if rows[i][j])
        if i != j:
            rows[i], rows[j] = rows[j], rows[i]
            determinant *= -1
        determinant *= rows[j][j]
        for i in range(j+1, len(rows)):
            scale = rows[i][j] / rows[j][j]
            rows[i] = [x - scale*y for x, y in zip(rows[i], rows[j])]
    assert determinant
    return determinant


def center_cochains():
    """Enumerate seam periods on two 3-tori joined by coordinate sheets."""
    n, h = 3, 2
    axes = range(3)
    vertices = tuple(product(range(n), range(n), range(n), range(h + 1)))

    def step(x, i):
        y = list(x)
        y[i] = (x[i] + 1) % n if i != 3 else x[i] + 1
        return tuple(y)

    def edges_on_circle(i, t):
        for k in range(n):
            yield tuple(k * int(i == j) for j in axes) + (t,)

    faces = []
    for x in vertices:
        if x[-1] in (0, h):
            faces.extend((x, i, j) for i, j in combinations(axes, 2))
    for t in range(h):
        for i in axes:
            faces.extend((x, i, 3) for x in edges_on_circle(i, t))

    count = 0
    for modulus in (2, 3):
        periods = tuple(product(range(modulus), repeat=3))
        for lower, upper in product(periods, repeat=2):
            def edge(x, i):
                # A vertex coboundary plus the seam choice on that slice.
                def phase(v):
                    a, b, c, t = v
                    return a*b + b*c + t*(a + 2*b + c)
                seam = 0
                if i < 3 and x[i] == n - 1:
                    seam = (lower if x[-1] < h else upper)[i]
                return (phase(x) - phase(step(x, i)) + seam) % modulus

            broken = set()
            for x, i, j in faces:
                defect = (edge(x, i) + edge(step(x, i), j)
                          - edge(step(x, j), i) - edge(x, j)) % modulus
                if defect:
                    assert j == 3
                    broken.add(i)
            assert broken == {i for i in axes if lower[i] != upper[i]}
            count += 1
    return count


def table_checks():
    """Check the relative-label table and the one-twist integral by counting."""
    total = 0
    for m in (2, 3, 4):
        space = list(product(range(3), range(m)))

        def kernel(x, y):
            a, g = x
            b, h = y
            return 1 + a*b + 2*int(g == h) + 5*int(x == y)

        def move(g, y):
            return (y[0], (y[1]+g) % m)

        def invariant(x, y):
            return Q(sum(kernel(x, move(g, y)) for g in range(m)), m)

        classes = {}
        twist, neutral = {}, {}
        for x, y in product(space, repeat=2):
            i, u = x
            j, v = y
            label = (i, j, (v-u) % m)
            classes[label] = classes.get(label, 0) + kernel(x, y)**2
            twist[i, j] = twist.get((i, j), 0) + kernel(x, y) * invariant(y, x)
            neutral[i, j] = neutral.get((i, j), 0) + invariant(x, y)**2
        assert twist == neutral
        for x, y in product(space, repeat=2):
            i, u = x
            j, v = y
            assert classes[i, j, (v-u) % m] == m * kernel(x, y)**2
            total += 1
    return total


def hypercube_checks():
    """Verify the partial sums at all prefixes using exact homogeneous kernels."""
    count = 0
    for m in range(2, 10):
        for level in (Q(1, 2), Q(2, 3), Q(9, 10)):
            def spectrum(parity):
                return [level**j for j in range(parity, m+1, 2)
                        for _ in range(comb(m, j))]
            odd, even = spectrum(1), spectrum(0)
            left = right = Q(0)
            for n, (a, b) in enumerate(zip(odd, even), 1):
                left += a
                right += b
                assert left**2 <= right * n
                if n == m:
                    assert right == 1 + (m - 1)*level**2
                    assert left == m*level
                count += 1
    return count


def polar_checks():
    """Include noncommuting absolute values from rational rotations."""
    vectors = [v for v in product(range(-2, 3), repeat=2) if any(v)]
    count = 0
    for v, w in product(vectors, repeat=2):
        # V=diag(v), W=U diag(w) R^t. U, R are orthogonal, scaled by
        # their common denominator 5 in the two traces below.
        for a, b, c, d in ((5, 0, 5, 0), (3, 4, 4, -3), (0, 5, 3, 4)):
            assert a*a+b*b == c*c+d*d == 25
            pairing = v[0]*(a*c*w[0] + b*d*w[1]) + v[1]*(b*d*w[0] + a*c*w[1])
            mod_trace = (abs(v[0])*(c*c*abs(w[0]) + d*d*abs(w[1]))
                         + abs(v[1])*(d*d*abs(w[0]) + c*c*abs(w[1])))
            assert pairing**4 <= 25**2 * mod_trace**2 * sum(x*x for x in v) * sum(x*x for x in w)
            count += 1
    return count


if __name__ == "__main__":
    print(f"SU(2) adjoint frame determinant {adjoint_frame()}")
    print(f"{center_cochains()} pairs of center period triples")
    print(f"{table_checks()} lifted table entries and exact neutral gluing")
    print(f"{hypercube_checks()} hypercube prefixes")
    print(f"{polar_checks()} polar comparisons")

