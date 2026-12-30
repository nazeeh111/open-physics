"""Deterministic tests for small_lp. Run directly, optionally with --bench."""

import argparse
import random
import sys
import unittest
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations
from math import lcm
from time import process_time
from unittest.mock import patch

from small_lp import Unbounded, _Basis, maximize, verify, verify_ray


def dot(a, x):
    return sum(u * v for u, v in zip(a, x, strict=True))


def determinant(A):
    """Independent Laplace expansion for the small reference cases."""
    if not A:
        return 1
    return sum(
        (-1) ** j * value * determinant([r[:j] + r[j + 1 :] for r in A[1:]])
        for j, value in enumerate(A[0])
        if value
    )


def vertex_max(rows, c):
    """Every instance sent here has explicit finite upper bounds."""
    n = len(c)
    system = rows + [(tuple(-int(i == j) for j in range(n)), 0) for i in range(n)]
    best = None
    for group in combinations(system, n):
        A = [a for a, b in group]
        den = determinant(A)
        if den == 0:
            continue
        x = tuple(
            F(determinant([a[:j] + (b,) + a[j + 1 :] for a, b in group]), den) for j in range(n)
        )
        if min(x) >= 0 and all(dot(a, x) <= b for a, b in rows):
            value = dot(c, x)
            if best is None or value > best:
                best = value
    return best


def planted(n, m, bits, rng):
    """A signed strictly diagonally dominant active system and loose extra rows."""
    point = tuple(rng.randint(1, 21) for _ in range(n))
    rows = []
    c = [0] * n
    radius = 1 << (bits - 5)
    for i in range(m):
        a = tuple(
            (1 << bits) * (-1) ** i if j == i else rng.randint(-radius, radius)
            for j in range(n)
        )
        b = dot(a, point)
        if i < n:
            c = [x + y for x, y in zip(c, a)]
        else:
            b += rng.getrandbits(bits + 1)
        rows.append((a, b))
    rng.shuffle(rows)
    return rows, tuple(c), point


def probe_problem(bits):
    """Integer LP from the three roots in the opening example of Moments.

    Coefficients sample log distances at rational points. Only the resulting
    discrete LP is tested, without any claim about replacing a continuous norm.
    """
    L = 10**12
    q = 2 * L + 1
    counts = (q, 2 * L, 1)
    roots = (F("0.7071067811835993"), F("-0.7071067811870533"), F(1))
    points = [F(i, 35) for i in range(-35, 35)] + [1 - F(1, q), 1 - F(1, 2 * q)]
    scale = 1 << bits
    with localcontext() as ctx:
        ctx.prec = bits + 15
        logs = []
        for x in points:
            d = [abs(x - z) for z in roots]
            logs.append(
                tuple(round(scale * (Decimal(a.numerator) / a.denominator).ln()) for a in d)
            )
    H = q * (max(abs(v) for a in logs for v in a) + 1)
    rows = []
    for a in logs:
        rows.extend([(a + (-1, 0), -H), (tuple(-u for u in a) + (0, -1), -H - dot(a, counts))])
    rows.extend([(tuple(int(i == j) for j in range(5)), u) for i, u in enumerate(counts)])
    rows.extend([((1, 1, 1, 0, 0), q), ((-1, -1, -1, 0, 0), -q)])
    # Both epigraphs achieve the same probe maximum at the half split.
    optimum = -2 * H - max(dot(a, counts) for a in logs)
    return rows, (0, 0, 0, -1, -1), optimum


class ExactLP(unittest.TestCase):
    def checked(self, rows, c):
        x, y = maximize(rows, c)
        self.assertTrue(verify(rows, c, x, y))
        self.assertIsInstance(y, tuple)
        if x is not None:
            self.assertIsInstance(x, tuple)
        self.assertTrue(all(type(z) is F for z in (x or ()) + y))
        return x, y

    def test_units_and_signs(self):
        rows = [((F(-6, 5), 0), F(-3, 7)), ((F(2, 9), 0), F(1, 5)), ((0, 15), 21)]
        c = (F(-14, 15), F(8, 7))
        x, y = self.checked(rows, c)
        self.assertEqual(x, (F(5, 14), F(7, 5)))
        self.assertEqual(y, (F(7, 9), 0, F(8, 105)))
        self.assertEqual(maximize(iter(rows), iter(c)), (x, y))
        self.assertEqual(self.checked([((-1,), -2)], (-10,))[0], (2,))
        self.assertEqual(self.checked([((-1,), -9)], (0,))[0], (9,))

    def test_empty_and_zero(self):
        self.assertEqual(self.checked([], ()), ((), ()))
        self.assertEqual(self.checked([], (-1, 0)), ((0, 0), ()))
        self.assertEqual(self.checked([((), 0)], ()), ((), (0,)))
        self.assertIsNone(self.checked([((), -1)], ())[0])
        self.assertIsNone(self.checked([((0, 0), -1)], (0, 0))[0])
        self.assertEqual(self.checked([((1, 0), 0), ((0, 0), 0)], (1, 0))[0], (0, 0))

    def test_ties_duplicates_and_cycling(self):
        # ETH Zurich, Simplex Method, Example 2.5, with the first two rows doubled.
        rows = [((1, -11, -5, 18), 0), ((1, -3, -1, 2), 0), ((1, 0, 0, 0), 1)]
        c = (10, -57, -9, -24)
        x, y = self.checked(rows, c)
        self.assertEqual(dot(c, x), 1)
        self.assertEqual(maximize(rows, c), (x, y))
        redundant = rows * 8 + [((0, 0, 0, 0), 0), ((2, 0, 0, 0), 2)]
        self.assertEqual(dot(c, self.checked(redundant, c)[0]), 1)
        tied = [((1, 1), 3), ((-1, -1), -3), ((2, 2), 6), ((3, 3), 9)] * 15
        x, _ = self.checked(tied, (1, 1))
        self.assertEqual(sum(x), 3)

    def test_farkas_and_nearly_coincident_constraints(self):
        N = (1 << 500) + 123
        rows = [((F(1, N),), F(1, N)), ((-N,), -N - F(1, N))]
        x, y = self.checked(rows, (F(17, 21),))
        self.assertIsNone(x)
        self.assertTrue(all(v > 0 for v in y))
        rows = [((N, 1), N + 1), ((N + 1, 1), N + 2), ((0, 0), 1)]
        self.assertEqual(self.checked(rows, (2 * N + 1, 2))[0], (1, 1))
        # An exact objective perturbation selects a different endpoint.
        for sign in (1, -1):
            c = (1 + F(sign, N), 1)
            expected = (1, 0) if sign > 0 else (0, 1)
            self.assertEqual(self.checked([((1, 1), 1)], c)[0], expected)

    def test_unbounded_witness(self):
        systems = [
            ([], (1,)),
            ([((-1,), -3)], (1,)),
            ([((1, -1), 0), ((-1, 1), 0), ((-1, 0), -2)], (2, -1)),
        ]
        for rows, c in systems:
            with self.assertRaises(Unbounded) as cm:
                maximize(rows, c)
            exc = cm.exception
            self.assertIsInstance(exc, ValueError)
            self.assertTrue(verify_ray(rows, c, exc.point, exc.ray))
            self.assertTrue(all(type(z) is F for z in exc.point + exc.ray))
        self.assertFalse(verify_ray([((1,), 2)], (1,), (1,), (1,)))
        self.assertFalse(verify_ray([], (-1,), (0,), (1,)))
        self.assertFalse(verify_ray([], (-1,), (-1,), (-1,)))
        self.assertFalse(verify_ray([((-1,), -1)], (1,), (0,), (1,)))

    def test_invalid_inputs_and_certificates(self):
        with self.assertRaises(ValueError):
            maximize([((1,), 1)], (1, 2))
        with self.assertRaises(TypeError):
            maximize([((1.0,), 1)], (1,))
        with self.assertRaises(TypeError):
            maximize([], (F(1), 0.5))
        rows = [((1,), 2)]
        for x, y in [
            ((3,), (1,)),
            ((2,), (0,)),
            ((1,), (1,)),
            ((-1,), (1,)),
            ((2,), (-1,)),
            ((2,), ()),
            ((), (1,)),
            (None, (0,)),
            (None, None),
            ((2.0,), (1,)),
            ((2,), (1.0,)),
        ]:
            self.assertFalse(verify(rows, (1,), x, y))
        self.assertFalse(verify([((-1,), -3)], (0,), None, (1,)))
        self.assertFalse(verify([((0,), 0)], (0,), None, (1,)))

    def test_small_independent_vertex_search(self):
        rng = random.Random(19481)
        for n, N in [(2, 48), (3, 18)]:
            for _ in range(N):
                rows = [(tuple(int(i == j) for j in range(n)), 3) for i in range(n)]
                rows += [
                    (tuple(rng.randint(-3, 3) for _ in range(n)), rng.randint(-3, 6))
                    for _ in range(4)
                ]
                c = tuple(rng.randint(-5, 5) for _ in range(n))
                x, _ = self.checked(rows, c)
                self.assertEqual(None if x is None else dot(c, x), vertex_max(rows, c))

    def test_basis_invariants(self):
        # Reconstruct the defining affine equations for every stored column.
        original = _Basis.pivot
        observed = []

        def instrument(basis, j, leaving):
            original(basis, j, leaving)
            observed.append(tuple(basis.ids))
            matrix = []
            for k, label in enumerate(basis.ids):
                if label < basis.size:
                    a = tuple(int(i == label) for i in range(basis.size))
                    rhs = 0
                else:
                    row, b = basis.rows[label - basis.size]
                    a = tuple(-z for z in row)
                    rhs = -b
                matrix.append(a)
                self.assertEqual(dot(a, basis.point), basis.scale * rhs)
                for h, col in enumerate(basis.directions):
                    self.assertEqual(dot(a, col), basis.scale * int(h == k))
            self.assertEqual(abs(determinant(matrix)), basis.scale)
            self.assertTrue(all(u >= 0 for u in basis.point))
            for a, b in basis.rows:
                self.assertLessEqual(dot(a, basis.point), b * basis.scale)

        rows, c, target = planted(4, 23, 169, random.Random(98))
        with patch.object(_Basis, "pivot", instrument):
            x, _ = self.checked(rows, c)
        self.assertEqual(x, target)
        self.assertTrue(observed)

    def test_wide_integers(self):
        rng = random.Random(117)
        for n, m, bits in [(2, 10, 150), (4, 150, 300), (7, 150, 500)]:
            rows, c, point = planted(n, m, bits, rng)
            self.assertEqual(self.checked(rows, c)[0], point)

    def test_sampled_logarithms(self):
        for bits in (150, 500):
            rows, c, opt = probe_problem(bits)
            self.assertEqual(len(rows), 149)
            x, _ = self.checked(rows, c)
            self.assertEqual(dot(x, c), opt)
            forced = rows + [((0, 0, 1, 0, 0), 0)]
            x, _ = self.checked(forced, c)
            self.assertLess(dot(x, c), opt)
            impossible = rows + [((0, 0, 0, 1, 1), -opt - 1)]
            self.assertIsNone(self.checked(impossible, c)[0])


def stress(cases):
    rng = random.Random(0x117)
    counts = [0, 0, 0]
    for case in range(cases):
        n, m = rng.randrange(0, 7), rng.randrange(16)

        def value(rational=case % 2):
            p = rng.randint(-7, 7)
            return F(p, rng.randint(1, 8)) if rational else p

        c = tuple(value() for _ in range(n))
        rows = [(tuple(value() for _ in range(n)), value()) for _ in range(m)]
        try:
            x, y = maximize(rows, c)
            ok = verify(rows, c, x, y)
            counts[int(x is None)] += 1
        except Unbounded as exc:
            ok = verify_ray(rows, c, exc.point, exc.ray)
            counts[2] += 1
        if not ok:
            raise RuntimeError(f"failed stress case {case}")
    print("Mixed integer/rational cases (optimal, infeasible, unbounded)", *counts)


def bench():
    rng = random.Random(117)
    for n, m, bits in [
        (2, 10, 150),
        (4, 150, 300),
        (7, 150, 500),
        (5, 149, 150),
        (5, 149, 500),
    ]:
        if n == 5:
            rows, c, _ = probe_problem(bits)
        else:
            rows, c, _ = planted(n, m, bits, rng)
        start = process_time()
        x, y = maximize(rows, c)
        end = process_time()
        if not verify(rows, c, x, y):
            raise RuntimeError("bad benchmark certificate")
        checked = process_time()
        print(
            f"{n} variables, {m} rows, {bits} bits, CPU ms solve {(end - start) * 1000:.3f}"
            f" verify {(checked - end) * 1000:.3f}"
        )


def price_integration(bits):
    """Optional project test. Supply price_check and peak on PYTHONPATH."""
    import price_check

    L = 10**12
    problem = {
        "k": 2,
        "q": 2 * L + 1,
        "sites": [["0.7071067811835993", 2 * L + 1], ["-0.7071067811870533", 2 * L], [1, 1]],
    }
    best = (L + 4, L - 3, 0)
    m = price_check.Model(problem, bits)
    limit = (m.value(best)[1] << m.extra) - 1
    prices, pairs = [], []
    for t in (2, 4):
        _, _, u, w = m.value((L + 1 + t, L - t, 0))
        pairs.append([[x.numerator, x.denominator] for x in (u, w)])
        a, c = m.plane(u, w)
        prices.append((a, limit - c))

    def close(domain):
        data = domain + prices
        x, y = maximize(data, (0, 0, 0))
        if x is not None or not verify(data, (0, 0, 0), x, y):
            raise ArithmeticError("expected a valid contradiction")
        factor = lcm(*(v.denominator for v in y))
        # Static rows start at zero. Prices are numbered -1,-2,...
        return [
            "no",
            [
                [i if i < len(domain) else len(domain) - 1 - i, int(v * factor)]
                for i, v in enumerate(y)
                if v
            ],
        ]

    def walk(domain, j):
        if j == 3:
            return ["one", list(best)]
        u = price_check.unit(3, j)
        v = tuple(-x for x in u)
        t = best[j]
        return [
            "fix",
            list(u),
            t,
            close(domain + [(u, t - 1)]),
            walk(domain + [(u, t), (v, -t)], j + 1),
            close(domain + [(v, -t - 1)]),
        ]

    proof = {
        "schema": price_check.SCHEMA,
        "interval": False,
        "input": problem,
        "bits": bits,
        "chosen": list(best),
        "cuts": pairs,
        "tree": walk(m.domain, 0),
    }
    result = price_check.verify(problem, proof, complete=True, exact=True)
    if not (result["complete"] and result["exact_choice"] and result["nodes"]["no"] == 6):
        raise ArithmeticError("project certificate failed")
    low, high = result["log_K"]["minimum"]
    scale = 1 << result["log_K"]["denominator_power"]
    if not (F("6.071575681785") < F(low, scale) <= F(high, scale) < F("6.071575681786")):
        raise ArithmeticError("log ratio disagrees with reference interval")
    print("Project checker accepted the exact three-exchange split", bits, "bits")


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--bench", action="store_true")
    args.add_argument("--price", action="store_true", help="run optional project integration")
    args.add_argument("--stress", type=int, default=0, metavar="COUNT")
    options = args.parse_args()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(ExactLP)
    if not unittest.TextTestRunner(verbosity=2).run(suite).wasSuccessful():
        sys.exit(1)
    if options.stress:
        stress(options.stress)
    if options.bench:
        bench()
    if options.price:
        for bits in (100, 350):
            price_integration(bits)
