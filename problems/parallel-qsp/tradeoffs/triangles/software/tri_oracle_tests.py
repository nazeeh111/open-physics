"""Reference tests for the exhaustive triangle study. Run python3 -BSO tri_oracle_tests.py."""

from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations_with_replacement
from math import comb, prod
from unittest import TestCase, main

from tri_cases import check_bound, check_report, input_record, inputs
from tri_oracle import (
    Oracle,
    controls,
    expand,
    halves,
    labeled,
    log_interval,
    maximum,
    read_sites,
    shape,
    squared_norm,
    tables,
)


def labeled_dp(problem):
    """Count ordered tables independently by convolution of legal row monomials."""
    k, q = problem["k"], problem["q"]
    radius = Q(problem.get("radius", q))
    target = tuple(x[-1] for x in problem.get("sites", problem.get("quadratics")))
    rows = []
    for multiset in combinations_with_replacement(range(len(target)), q):
        row = tuple(multiset.count(j) for j in range(len(target)))
        if all(abs(x - Q(m, k)) <= radius for x, m in zip(row, target, strict=True)):
            rows.append(row)
    counts = {(0,) * len(target): 1}
    for _ in range(k):
        next_counts = Counter()
        for state, ways in counts.items():
            for row in rows:
                total = tuple(x + y for x, y in zip(state, row, strict=True))
                if all(x <= m for x, m in zip(total, target, strict=True)):
                    next_counts[total] += ways
        counts = next_counts
    return counts[target]


class EnumerationTests(TestCase):
    def test_study_inventory(self):
        digest = sha256()
        total = ordered = 0
        for p, bits in inputs(512):
            digest.update(input_record(p, bits))
            _, m = read_sites(p)
            radius = Q(p.get("radius", p["q"]))
            groups = tuple(tables(m, p["k"], p["q"], radius))
            self.assertEqual(len(groups), len(set(groups)))
            self.assertTrue(all(g == tuple(sorted(g)) for g in groups))
            count = sum(map(labeled, groups))
            self.assertEqual(count, labeled_dp(p))
            total += len(groups)
            ordered += count
        self.assertEqual((total, ordered), (5353, 223927))
        self.assertEqual(
            digest.hexdigest(),
            "d9a719f44312223630268935e1e249ca148f0e0524457a23201c2feb12fe9f0c",
        )

    def test_radius_boundary(self):
        p = {"k": 3, "q": 2, "radius": "2/3", "sites": [[-1, 2], [1, 4]]}
        rows = ((0, 2), (1, 1), (1, 1))
        result = Oracle(p).audit(rows)
        self.assertEqual((result["tables"], result["labeled_tables"]), (1, 3))
        self.assertTrue(result["exact"])
        with self.assertRaisesRegex(ValueError, "no feasible"):
            Oracle(dict(p, radius="0.66666"))
        allowed = Oracle({k: v for k, v in p.items() if k != "radius"})
        self.assertEqual((len(allowed.products), allowed.labeled_tables), (2, 6))

    def test_known_worse_table(self):
        p = {"k": 2, "q": 2, "sites": [[-1, 2], [1, 2]]}
        ref = Oracle(p)
        worse = ref.audit(((2, 0), (0, 2)))
        self.assertEqual(worse["chosen"], (256, 256))
        self.assertEqual(worse["minimum"], (1, 1))
        self.assertFalse(worse["exact"])
        self.assertEqual(worse["better"], ((1, 1), (1, 1)))
        self.assertTrue(ref.audit(worse["better"])["exact"])
        with self.assertRaisesRegex(ValueError, "infeasible"):
            Oracle(dict(p, radius=0)).audit(((2, 0), (0, 2)))

    def test_unit_by_powers(self):
        p = {"k": 2, "q": 2, "quadratics": [[-1, "1/7", 2], [1, "1/5", 2]]}
        ref = Oracle(p)
        self.assertNotEqual(*ref.costs[(1, 1)])
        self.assertEqual(ref.audit([(1, 1)] * 2)["chosen"], (1, 1))

    def test_cancel_and_resolve(self):
        p, _ = list(inputs(20))[19]
        tied = ((0, 0, 2), (0, 1, 1), (0, 1, 1), (1, 0, 1))
        result = Oracle(p).audit(tied)
        self.assertTrue(result["exact"])
        self.assertEqual(result["canceled_ties"], 1)
        p, _ = list(inputs(8))[7]
        group = ((1, 0, 3), (2, 1, 1))
        low = Oracle(p, 1).audit(group)
        self.assertFalse(low["exact"])
        self.assertEqual(low["unresolved"], 2)
        self.assertTrue(Oracle(p, 80).audit(group)["exact"])


class NormTests(TestCase):
    def test_height_and_reflection(self):
        p = {"k": 2, "q": 1, "sites": [["1/3", "-2/5", 1], ["-1/3", "2/5", 1]]}
        q = {"k": 2, "q": 1, "quadratics": [["1/3", "4/25", 1], ["-1/3", "4/25", 1]]}
        a, b = Oracle(p), Oracle(q)
        self.assertEqual(a.products, b.products)
        self.assertEqual(a.full, b.full)
        self.assertEqual(shape(a.sites, (0, 1)), shape(a.sites, (1, 0)))
        exact = Q(16, 9) + Q(4, 25)
        self.assertEqual(a.costs[(1, 0)], (exact, exact))
        c = Oracle({"k": 3, "q": 2, "quadratics": [[".25", "1/3", 6]]})
        self.assertEqual(c.full, ((Q(25, 16) + Q(1, 3)) ** 6,) * 2)
        self.assertEqual(c.audit([(2,)] * 3)["minimum"], (1, 1))

    def test_polynomial_and_scaled_children(self):
        sites = ((Q(-1), Q(0)), (Q(1, 2), Q(2, 7)), (Q(0), Q(0)))
        row = (2, 1, 3)
        poly, den = expand(sites, row)
        curve, scale = controls(poly, den)
        left, right = halves(curve)
        degree = len(poly) - 1

        def value(c, t, d):
            return (
                sum(
                    x * comb(degree, i) * t**i * (1 - t) ** (degree - i)
                    for i, x in enumerate(c)
                )
                / d
            )

        for j in range(21):
            t = Q(j, 20)
            x = 2 * t - 1
            expected = prod(
                ((x - a) ** 2 + h) ** m for (a, h), m in zip(sites, row, strict=True)
            )
            self.assertEqual(sum(v * t**i for i, v in enumerate(poly)) / den, expected)
            self.assertEqual(value(curve, t, scale), expected)
            half, u = (left, 2 * t) if 2 * t <= 1 else (right, 2 * t - 1)
            self.assertEqual(value(half, u, scale << degree), expected)

    def test_continuous_extrema(self):
        # x(1-x^2) has equal peaks in modulus at the irrational points ±1/sqrt(3).
        sites = tuple((Q(x), Q(0)) for x in (-1, 0, 1))
        lo, hi = maximum(*expand(sites, (1, 1, 1)), 93)
        self.assertLessEqual(lo, Q(4, 27))
        self.assertLessEqual(Q(4, 27), hi)
        self.assertLessEqual((hi - lo) * (1 << 93), lo)
        # Both endpoint estimates are zero. The maximum is off the dyadic grid.
        peak = Q(4, 3) ** 4 * Q(2, 3) ** 2
        self.assertEqual(squared_norm(sites, (2, 0, 1), 90), (peak, peak))

    def test_signed_log_exponents(self):
        # Direct rational atanh series, with geometric upper bound on the tail.
        for x in (Q(1), Q(2), Q(3, 2), Q(101, 100)):
            z = (x - 1) / (x + 1)
            partial = sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(64))
            tail = z**129 / (129 * (1 - z * z))
            lo, hi = log_interval((x, x), 96)
            self.assertLessEqual(lo, partial)
            self.assertGreaterEqual(hi, partial + tail)
            lo, hi = log_interval((1 / x, 1 / x), 96)
            self.assertLessEqual(lo, -partial - tail)
            self.assertGreaterEqual(hi, -partial)
        self.assertEqual(log_interval((Q(1), Q(1)), 96), (0, 0))


class ReportTests(TestCase):
    def test_independent_containment_and_padding(self):
        ref = Oracle({"k": 2, "q": 1, "sites": [[0, 2]]})
        doc = {"vertices": [[1, 0]]}
        report = {
            "complete": True,
            "criterion": "unit",
            "exact_choice": True,
            "log_K": {"denominator_power": 24, "chosen": [0, 0], "minimum": [0, 0]},
            "log_full": [0, 0],
            "rows": [{"counts": [1], "times": 2, "log_norm": [0, 0]}],
        }
        self.assertTrue(check_report(ref, 8, doc, report)["exact"])
        with self.assertRaisesRegex(ValueError, "padding"):
            check_report(ref, 8, dict(doc, vertices=[[0, 1]]), report)
        for key in ("chosen", "minimum"):
            bad = dict(report, log_K={**report["log_K"], key: [1, 2]})
            with self.assertRaisesRegex(ValueError, key):
                check_report(ref, 8, doc, bad)
        with self.assertRaisesRegex(ValueError, "full"):
            check_report(ref, 8, doc, dict(report, log_full=[-2, -1]))
        # The exact reference interval includes zero. Mere overlap is insufficient.
        with self.assertRaisesRegex(ValueError, "ratio"):
            check_bound("ratio", [0, 0], 24, (Q(1), Q(5, 4)), 88)


if __name__ == "__main__":
    main()
