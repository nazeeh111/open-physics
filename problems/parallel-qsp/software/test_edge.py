"""Adverse cases and independent checks of the central-slope implementation."""

from collections import Counter
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from io import StringIO
from itertools import combinations
from math import prod
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from unittest import TestCase

from edge_check import all_counts, exp_price, parse, read, verify
from edge_eight import A, B, evaluate
from edge_split import closest, optimize, run, solve
from edge_suite import cloud, item, lattice, one, perturbed, suite


class Slopes(TestCase):
    def test_multiples(self):
        for q in (2, 4, 128, 2**80):
            original = one(q)
            for sign in [1, -1]:
                inp = item(
                    original["den"],
                    [(a * sign, m) for a, m in reversed(original["slopes"])],
                )
                proof, report = solve(inp)
                self.assertTrue(report["exact_choice"])
                self.assertEqual(report["slope"], "1/32")
                self.assertEqual(report["trials_hi"], report["trials_lo"])
                self.assertEqual(verify(inp, proof, True), report)
        _, r = solve(item(128, [(128, 1), (132, 3), (-131, 4)]))
        self.assertEqual(r["slope"], "1/64")
        self.assertTrue(r["exact_choice"])

    def test_bits(self):
        self.assertEqual(list(closest(0b10111, 0)), [0, 1])
        self.assertEqual(list(closest(0b10111, 3)), [2, 4])
        self.assertEqual(list(closest(0b10111, -(10**90))), [0])
        self.assertEqual(list(closest(0b10111, 10**90)), [4])

    def test_brute(self):
        rng = Random(913)
        for q in (2, 4, 6):
            for case in range(25):
                # Use affine progressions of different origins and sometimes different steps.
                scale, offset = rng.choice((1, 3, 5, 7)), rng.randrange(3)
                left = [800 + offset + scale * rng.randint(1, 5) for _ in range(q)]
                right = list(left)
                for _ in range(q * 2):
                    i, j = rng.sample(range(q), 2)
                    if right[i] + scale <= 850 and right[j] - scale >= 800:
                        right[i] += scale
                        right[j] -= scale
                if case % 2 == 0:
                    i, j = 0, 1
                    if right[i] < 850 and right[j] > 800:
                        right[i] += 1
                        right[j] -= 1
                z = left + [-a for a in right]
                sample = item(800, Counter(z).items())
                target = min(abs(sum(c)) for c in combinations(z, q))
                d, v, m, cap = parse(sample)
                self.assertEqual(cap, q)
                bag = optimize(v, m, q)
                self.assertEqual(
                    abs(sum(a * c for a, c in zip(v, bag, strict=True))), target
                )
                p, r = solve(sample)
                self.assertEqual(Q(r["slope"]), Q(target, d))
                self.assertEqual(verify(sample, p), r)

    def test_price_enclosure(self):
        # Direct rational values independent of the Taylor and exponential estimates.
        for spec in [one(4), perturbed(), lattice(4, 31), lattice(4, 11)]:
            doc, report = solve(spec)
            d, v, m, _ = parse(spec)
            z = [Q(a, d) for a in v]
            rows = [doc["row"], [k - j for j, k in zip(doc["row"], m, strict=True)]]
            for row, bounds in zip(rows, report["log_norms"], strict=True):
                a, b = Q(-1, 8), Q(1, 8)
                for _ in range(130):
                    c = (a + b) / 2
                    derivative = sum(
                        t * x / (1 + c * x) for t, x in zip(row, z, strict=True)
                    )
                    if derivative > 0:
                        a = c
                    else:
                        b = c
                val = prod((1 + a * x) ** t for t, x in zip(row, z, strict=True))
                upper = prod(
                    max(1 + a * x, 1 + b * x) ** t for t, x in zip(row, z, strict=True)
                )
                lo, hi = map(Q, bounds)
                self.assertLessEqual(exp_price(lo, False), val + Q(1, 10**37))
                self.assertGreaterEqual(exp_price(hi, True), upper - Q(1, 10**37))

    def test_perturbation(self):
        costs = evaluate(None, True)
        self.assertLess(costs[A][0], costs[B][0])
        self.assertGreater(costs[A][1], costs[B][2])
        self.assertEqual(evaluate(None, False)[A][0], Q(7, 1024))
        inp = perturbed()
        doc, report = solve(inp)
        self.assertFalse(report["exact_choice"])
        self.assertGreater(Q(report["K_row_lo"]), costs[B][2])
        self.assertRaises(ValueError, verify, inp, doc, True)

    def test_congruence(self):
        for q in (4, 16, 64):
            sample = cloud(q, False)
            p, r = solve(sample)
            self.assertFalse(r["exact_choice"])
            self.assertEqual(r["trials_hi"], 73780 * q + 1)
            self.assertRaises(ValueError, verify, sample, p, True)
            self.assertTrue(solve(cloud(q, True))[1]["exact_choice"])

    def test_unit(self):
        for q in (2, 256, 2**110):
            spec = item(1, [(1, q), (-1, q)])
            doc, r = solve(spec)
            self.assertTrue(verify(spec, doc, True)["exact_choice"])
            self.assertEqual(r["log_min"], ["0", "0"])
            self.assertEqual(r["trials_hi"], 73780 * q)
            if q >= 256:
                self.assertEqual(r["serial_hi"], 73781)

    def test_rejections(self):
        spec = one(4)
        proof, _ = solve(spec)
        for k, v in (
            ("row", [2, False, 2]),
            ("row", [True, 1, 2]),
            ("row", [2, 1, 2]),
            ("row", [-1, 1, 4]),
            ("row", [1, 1, 1, 1]),
            ("rule", "unit"),
            ("rule", "unknown"),
            ("more", False),
            ("input", one(16)),
        ):
            bad = dict(proof)
            bad[k] = v
            self.assertRaises(ValueError, verify, spec, bad)
        bad = deepcopy(proof)
        bad["input"]["slopes"][1][1] = True
        self.assertRaises(ValueError, verify, spec, bad)
        p, _ = solve(lattice(4, 11))
        p["rule"] = "one"
        self.assertRaises(ValueError, verify, p["input"], p)
        p, _ = solve(lattice(4, 11))
        p["row"] = [1, 0, 1, 0, 0, 1, 0, 1]
        self.assertRaises(ValueError, verify, p["input"], p)

    def test_inputs(self):
        for s in (
            None,
            {},
            item(1, [(1, 2), (1, 2), (-1, 4)]),
            item(1, [(1, 2), (-2, 2)]),
            item(64, [(64, 2), (-65, 2)]),
            item(1, [(1, 3), (-1, 3)]),
            item(True, [(1, 2), (-1, 2)]),
            item(1, [(1, 2), (-1, True)]),
        ):
            self.assertRaises(ValueError, parse, s)
        with TemporaryDirectory() as folder:
            f = Path(folder) / "bad.json"
            f.write_text('{"den":1,"den":2}')
            self.assertRaises(ValueError, read, f)

    def test_boundaries(self):
        _, z, m, q = parse(lattice(4, 11))
        self.assertRaises(ValueError, optimize, z, m, q, 1)
        self.assertRaises(ValueError, all_counts, z, m, q, 2)
        self.assertRaises(ValueError, exp_price, Q(-1), True)

    def test_resume(self):
        import json

        with TemporaryDirectory() as folder, redirect_stdout(StringIO()):
            d = Path(folder)
            f, g = d / "in.json", d / "proof.json"
            f.write_text(json.dumps(perturbed()))
            self.assertRaises(ValueError, run, f, g, True, True)
            self.assertFalse(g.exists())
            r = run(f, g)
            saved = g.read_bytes()
            self.assertEqual(r, run(f, g))
            self.assertRaises(ValueError, run, f, g, False, True)
            f.write_text(json.dumps(one(4)))
            self.assertRaises(ValueError, run, f, g)
            self.assertEqual(saved, g.read_bytes())
            self.assertRaises(ValueError, suite, d, False)
