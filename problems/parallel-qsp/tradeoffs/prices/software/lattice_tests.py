"""Tests against direct rational geometry, support functions and project inputs."""

import argparse
import random
import sys
import unittest
from collections import Counter
from fractions import Fraction as Q
from math import ceil, factorial, floor, gcd, prod
from time import process_time
from unittest.mock import patch

import lattice as geom
from price_check import dot, minus, unit
from small_lp import maximize, verify


def determinant(rows):
    """Rational elimination independent of the code under test."""
    A = [list(map(Q, a)) for a in rows]
    det = Q(1)
    for j, row in enumerate(A):
        if not row[j]:
            i = next((i for i in range(j + 1, len(A)) if A[i][j]), None)
            if i is None:
                return Q(0)
            A[j], A[i] = A[i], A[j]
            row = A[j]
            det = -det
        det *= row[j]
        for i in range(j + 1, len(A)):
            if A[i][j]:
                q = A[i][j] / row[j]
                A[i] = [x - q * y for x, y in zip(A[i], row)]
    return det


def rank(rows):
    A = [tuple(map(Q, a)) for a in rows]
    basis = {}
    for a in A:
        for j, b in sorted(basis.items()):
            a = tuple(x - a[j] * y for x, y in zip(a, b))
        i = next((j for j, x in enumerate(a) if x), None)
        if i is not None:
            basis[i] = tuple(x / a[i] for x in a)
    return len(basis)


def direct_round(coords, D, L):
    """Compute the orthogonal updates from scratch with Fraction objects."""
    n = len(coords)
    weights = (Q(1, n),) * n
    orth = []
    norms = []
    z = []
    for i, row in enumerate(zip(*coords, strict=True)):
        mean = Q(sum(row), n)
        col = tuple(x - mean for x in row)
        for j, b in enumerate(orth):
            mu = dot(col, b) / norms[j]
            if mu != Q(L[i][j], D[j + 1]) or abs(mu) > Q(1, 2):
                raise ArithmeticError("incorrect reduction coefficient")
            col = tuple(u - mu * v for u, v in zip(col, b))
        q = dot(col, col)
        if q != Q(D[i + 1], D[i]) or q <= 0:
            raise ArithmeticError("incorrect orthogonal length")
        if i and (q + mu * mu * norms[-1]) < Q(11, 12) * norms[-1]:
            raise ArithmeticError("unreduced adjacent pair")
        orth.append(col)
        norms.append(q)
        value = dot(weights, row)
        y = floor(value)
        if value - y > Q(1, 2) or (value - y == Q(1, 2) and y < 0):
            y += 1
        weights = tuple(u + (y - value) * v / q for u, v in zip(weights, col))
        z.append(y)
    return tuple(z), weights


def shears(r, rng, steps, amplitude):
    """Generate an invertible integer chart and the inverse by column operations."""
    W = [list(unit(r, i)) for i in range(r)]
    T = [list(unit(r, i)) for i in range(r)]
    for _ in range(steps):
        i, j = rng.sample(range(r), 2)
        q = rng.choice((-1, 1)) * rng.randint(1, amplitude)
        W[i] = [a + q * b for a, b in zip(W[i], W[j])]
        for row in T:
            row[j] -= q * row[i]
    return list(map(tuple, W)), list(map(tuple, T))


def box_model(W, T, bounds, fixed, weights, hidden=0):
    """Translate a sheared box into the positive orthant, with optional equations."""
    r = len(W)
    bounds = [(Q(l), Q(h)) for l, h in bounds]
    size = [ceil(max(abs(l), abs(h))) for l, h in bounds]
    origin = tuple(1 + dot(tuple(map(abs, row)), size) for row in T)
    offset = tuple(l + w * (h - l) for (l, h), w in zip(bounds, weights))
    point = tuple(v + dot(row, offset) for v, row in zip(origin, T))
    rows = []
    eq = []
    for j, (a, (l, h)) in enumerate(zip(W, bounds)):
        b = dot(a, origin)
        rows.extend([(a, b + h), (minus(a), -b - l)])
        if j < fixed - hidden:
            if h != l:
                raise ArithmeticError("bad fixed coordinate")
            scale = h.denominator
            eq.append((tuple(x * scale for x in a), int((b + h) * scale)))
    if eq:
        a, b = eq[0]
        eq.extend([(tuple(-7 * x for x in a), -7 * b), ((0,) * r, 0)])
        eq.reverse()

    def support(a):
        v = dot(a, origin)
        lo = hi = v
        for col, (l, h) in zip(zip(*T), bounds):
            c = dot(a, col)
            lo += min(c * l, c * h)
            hi += max(c * l, c * h)
        return lo, hi

    return rows, eq, point, support, prod(h - l for l, h in bounds[fixed:])


def random_box(rng, d, fixed, case):
    r = d + fixed
    W, T = shears(r, rng, 2 * r + 1, 7)
    bounds = [(0, 0)] * fixed
    weights = []
    for j in range(r):
        weights.append(rng.choice((Q(0), Q(1), Q(1, 2), Q(2, 7), Q(11, 13))))
    for j in range(d):
        lo = Q(rng.randint(-9, 9), rng.randint(1, 11))
        if case == "thin" and j == 0:
            bounds.append((Q(1, 3), Q(2, 3)))
        elif case == "narrow" and j == 0:
            bounds.append((lo, lo + rng.randint(2, 11)))
        else:
            bounds.append((lo, lo + rng.randint(1000, 3000)))
    if case == "fractional":
        bounds[0] = (Q(1, 7), Q(1, 7))
    return box_model(W, T, bounds, fixed, weights, int(case == "hidden"))


def polygon_rows(vertices):
    rows = []
    for (x, y), (z, w) in zip(vertices, vertices[1:] + vertices[:1]):
        a = (w - y, x - z)
        rows.append((a, dot(a, (x, y))))
    return rows


def twice_area(v):
    return abs(sum(x * w - y * z for (x, y), (z, w) in zip(v, v[1:] + v[:1])))


def clipped(v, a, x):
    ans = []
    for p, q in zip(v, v[1:] + v[:1]):
        s = dot(a, p) - dot(a, x)
        t = dot(a, q) - dot(a, x)
        if s >= 0:
            ans.append(p)
        if s * t < 0:
            ans.append(tuple(u + Q(s, s - t) * (w - u) for u, w in zip(p, q)))
    return ans


def checked(rows, eq, point, support=None, box_volume=None):
    """Check all requested properties, including the stronger sample threshold."""
    r = len(point)
    equations = [a for a, _ in eq]
    d = r - rank(equations)
    reductions = []
    run = geom._reduce

    def capture(forms, vertices):
        result = run(forms, vertices)
        reductions.append((tuple(vertices), result))
        return result

    with patch.object(geom, "_reduce", capture):
        v, lo, hi = geom.deep_or_levels(r, rows, eq, point)
    if type(v) is not tuple or len(v) != r or not all(type(x) is int for x in v):
        raise ArithmeticError("wrong output format")
    previous = Q(0)
    for vertices, (forms, D, L) in reductions:
        projected = geom._coordinates(forms, vertices)
        matrix = [(1, *c) for c in projected]
        volume_scale = abs(determinant(matrix))
        if (d + 1) * D[-1] != D[0] * volume_scale**2:
            raise ArithmeticError("incorrect centered determinant")
        if previous and volume_scale <= Q(3, 2) * previous:
            raise ArithmeticError("simplex failed to grow")
        if box_volume and not (
            box_volume <= 2**d * volume_scale and volume_scale <= factorial(d) * box_volume
        ):
            raise ArithmeticError("simplex volume bounds failed")
        previous = volume_scale

    if lo is None:
        if hi is not None or min(v) < 0 or any(dot(a, v) > b for a, b in rows):
            raise ArithmeticError("infeasible point")
        if not reductions:
            raise ArithmeticError("missing simplex")
        vertices, (forms, D, L) = reductions[-1]
        coords = geom._coordinates(forms, vertices)
        if Q(D[1], D[0]) < d * (d + 1) * sum(Q(3, 2) ** i for i in range(d)):
            raise ArithmeticError("sample failed the determinant threshold")
        if previous**2 < (d + 1) * (d * (d + 1)) ** d:
            raise ArithmeticError("insufficient volume")
        x, weights = direct_round(coords, D, L)
        if geom._image(forms, v) != x or min(weights) < Q(1, 2 * (d + 1)):
            raise ArithmeticError("insufficient barycentric depth")
        if v != tuple(dot(weights, col) for col in zip(*vertices)):
            raise ArithmeticError("lift failed")
        status = "center"
    else:
        if type(lo) is not int or type(hi) is not int or gcd(*v) != 1:
            raise ArithmeticError("nonintegral bounds or nonprimitive form")
        if support is None:
            x, y = maximize(rows, v)
            u, w = maximize(rows, minus(v))
            if not verify(rows, v, x, y) or not verify(rows, minus(v), u, w):
                raise ArithmeticError("bad support certificate")
            left, right = dot(v, u), dot(v, x)
        else:
            left, right = support(v)
        if (lo, hi) != (ceil(left), floor(right)):
            raise ArithmeticError("wrong interval of integer levels")
        if hi - lo + 1 > geom.level_bound(d):
            raise ArithmeticError("branching bound exceeded")
        if hi >= lo and rank(equations + [v]) != r - d + 1:
            raise ArithmeticError("no rank increase")
        status = "empty" if hi < lo else "levels"
    return (v, lo, hi), status, len(reductions)


class Geometry(unittest.TestCase):
    def test_level_bound(self):
        for d in range(2, 79):
            length = geom.level_bound(d)
            square = 9 * d * (d + 1) ** 2 * sum(Q(3, 2) ** j for j in range(d))
            self.assertLess((length - 1) ** 2, square)
            self.assertGreaterEqual(length**2, square)

    def test_single_level_and_empty_integer_interval(self):
        # Full-dimensional narrow slabs. There is no fixed coordinate here.
        for lo, hi, expected in [(Q(2, 3), Q(5, 3), (1, 1)), (Q(1, 3), Q(2, 3), (1, 0))]:
            rows = [((1, 0), 20), ((0, 1), hi), ((0, -1), -lo)]
            (a, left, right), _, _ = checked(rows, [], (2, lo))
            self.assertEqual(a, (0, 1))
            self.assertEqual((left, right), expected)
        # A singleton can be hidden in a high nominal dimension.
        point = (Q(1, 3), Q(7), Q(12), Q(1, 5))
        rows = []
        for i, w in enumerate(point):
            a = unit(4, i)
            rows.extend([(a, w), (minus(a), -w)])
        _, status, _ = checked(rows, [], point)
        self.assertEqual(status, "empty")

    def test_integer_chart(self):
        rng = random.Random(9917)
        for r, d in [(2, 2), (6, 2), (8, 5), (13, 3), (24, 2)]:
            W, _ = shears(r, rng, 3 * r, 17)
            eq = [(a, 0) for a in W[: r - d]]
            eq += eq[::2]
            fixed, free = geom._chart(r, eq)
            self.assertEqual(len(free), d)
            self.assertEqual(abs(determinant(fixed + free)), 1)
            self.assertEqual(rank(fixed + [a for a, _ in eq]), r - d)
        # No individual primitive equation exposes the half-integer obstruction.
        eq = [((1, 1, 0, 0), 1), ((1, -1, 0, 0), 0)]
        rows = eq + [(minus(a), -b) for a, b in eq] + [(unit(4, i), 1000) for i in (2, 3)]
        result, status, _ = checked(rows, eq, (Q(1, 2), Q(1, 2), 0, 0))
        self.assertEqual(status, "empty")
        self.assertEqual(rank([a for a, _ in eq] + [result[0]]), 2)

    def test_orthogonal_reduction_and_rounding(self):
        rng = random.Random(116241)
        for d in range(1, 8):
            for _ in range(4):
                v = [
                    tuple(Q(rng.randint(-9999, 9999), rng.randint(1, 43)) for _ in range(d))
                    for _ in range(d + 1)
                ]
                forms, D, L = geom._reduce([unit(d, i) for i in range(d)], v)
                self.assertEqual(abs(determinant(forms)), 1)
                coords = geom._coordinates(forms, v)
                self.assertEqual(geom._gram(coords), (D, L))
                image, w = direct_round(coords, D, L)
                self.assertEqual(geom._rounded_image(coords, D, L), image)
                self.assertEqual(geom._barycentric(coords, image), w)

    def test_nontrivial_equality_lift(self):
        # Relative coordinates satisfy 3u0+5u1+7u2 = 10110 and a fourth coordinate is free.
        a = (3, 5, 7, 0)
        eq = [(a, 10110), (tuple(19 * t for t in a), 19 * 10110)]
        rows = [(a, 10110), (minus(a), -10110), (unit(4, 3), 2000)]
        result, status, _ = checked(rows, eq, (0, 0, Q(10110, 7), 17))
        self.assertEqual(status, "center")
        self.assertEqual(dot(a, result[0]), 10110)
        self.assertEqual(geom.deep_or_levels(4, rows, eq, (0, 0, Q(10110, 7), 17)), result)

    def test_growth_and_area(self):
        # Bad initial triangle. The far endpoint replaces its first vertex.
        v = [(7, 22), (Q(49, 2), 21), (33, 218), (Q(49, 2), 220)]
        rows = polygon_rows(v)
        (center, _, _), status, count = checked(rows, [], (20, 120))
        self.assertEqual(status, "center")
        self.assertEqual(count, 2)
        for i in range(-9, 10):
            for j in (-3, -1, 1, 3):
                part = clipped(v, (i, j), center)
                self.assertGreaterEqual(144 * twice_area(part), twice_area(v))

    def test_exact_center_but_too_small(self):
        # Integral barycenter alone is insufficient for a sampling step.
        for d in range(2, 8):
            rows = [(unit(d, i), d + 1) for i in range(d)]
            _, status, _ = checked(rows, [], (0,) * d)
            self.assertEqual(status, "levels")

    def test_cubes_at_scale(self):
        for d in range(2, 8):
            W = [unit(d, i) for i in range(d)]
            model = box_model(W, W, [(0, 10**60)] * d, 0, [Q(2, 7)] * d)
            _, status, _ = checked(*model)
            self.assertEqual(status, "center")

    def test_thin_fibonacci_chart(self):
        a, b = 1, 1
        for _ in range(590):
            a, b = b, a + b
        c = a + b
        sign = a * c - b * b
        W = [(c, b), (b, a)]
        T = [(sign * a, -sign * b), (-sign * b, sign * c)]
        N = 1 << 500
        bounds = [(Q(1, N), 1 - Q(1, N)), (-N, N)]
        model = box_model(W, T, bounds, 0, [Q(1, 2), Q(11, 19)])
        (form, _, _), status, _ = checked(*model)
        self.assertEqual(status, "empty")
        self.assertIn(form, (W[0], minus(W[0])))

    def test_hidden_faces_and_redundancy(self):
        rng = random.Random(991222)
        for d in (2, 3):
            for case in ("thin", "narrow", "wide", "fractional", "hidden"):
                rows, eq, p, s, v = random_box(rng, d, 2, case)
                rows = rows * 2 + [((0,) * len(p), 0)]
                _, status, _ = checked(rows, eq, p, s, v)
                if case in ("fractional", "thin"):
                    self.assertEqual(status, "empty")
                if case == "hidden":
                    self.assertEqual(status, "levels")
                if case == "wide":
                    self.assertEqual(status, "center")


def stress(trials):
    rng = random.Random(212121)
    counts = Counter()
    largest = 0
    start = process_time()
    for i in range(trials):
        case = ("thin", "narrow", "wide", "fractional", "hidden")[i % 5]
        fixed = rng.randint(int(case in ("fractional", "hidden")), 3)
        d = rng.randint(2, 5)
        model = random_box(rng, d, fixed, case)
        _, status, n = checked(*model)
        counts[status] += 1
        largest = max(largest, n)
    print(
        "Sheared boxes",
        dict(counts),
        "largest number of simplices",
        largest,
        "CPU seconds",
        round(process_time() - start, 3),
    )


def dense_cases():
    """Large unrelated rational coordinates, with seven free variables at most."""
    rng = random.Random(121)
    for d, bits in [(3, 150), (4, 250), (5, 500), (7, 500)]:
        q = 1 << bits
        p = tuple(range(100000, 100000 + d))
        rows = []
        for i in range(d):
            a = tuple(q * int(i == j) + rng.randrange(-(q // 32), q // 32) for j in range(d))
            b = dot(a, p)
            rows.extend([(a, b + q * 1000), (minus(a), -b + q * 1500)])
        start = process_time()
        result, status, _ = checked(rows, [], p)
        if status != "center":
            raise ArithmeticError("the dense example must return a center")
        print("Dense", d, bits, result[0], "CPU seconds", round(process_time() - start, 4))


def project_cases():
    """Run on three-dimensional relaxations for the stress instances."""
    from examples import inputs
    from price_solve import Search

    for power, index, bits in (
        (12, 1, 96),
        (12, -4, 120),
        (48, 3, 240),
        (64, -4, 155),
        (128, -4, 270),
    ):
        problem = inputs(power, index < 0, abs(index))
        search = Search(problem, bits, interval=True)
        model = search.m
        threshold = ((search.best - search.margin) << model.extra) - 1
        rows = model.domain + [(a, threshold - v) for a, v in search.planes]
        eq = [(unit(model.r, model.anchor), 0)]
        cost = (0,) * model.r
        x, y = maximize(rows, cost)
        if x is None or not verify(rows, cost, x, y):
            raise ArithmeticError("project LP failed")
        result, status, _ = checked(rows, eq, x)
        print("Project", power, index, bits, status, result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=0)
    parser.add_argument("--dense", action="store_true")
    parser.add_argument("--project", action="store_true")
    args = parser.parse_args()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Geometry)
    if not unittest.TextTestRunner(verbosity=2).run(suite).wasSuccessful():
        sys.exit(1)
    if args.trials:
        stress(args.trials)
    if args.dense:
        dense_cases()
    if args.project:
        project_cases()
