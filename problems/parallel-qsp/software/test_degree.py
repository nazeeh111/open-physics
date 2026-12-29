"""Adversarial and exhaustive checks of the prescribed-degree optimizer."""

import itertools
import random
import subprocess
import sys
import tempfile
import unittest
from copy import deepcopy
from fractions import Fraction
from pathlib import Path

import degree as maker
import degree_check as reader
from cheb_power import evaluate
from cheb_power_check import sample_score, samples
from solve import save
from verify import read


class DegreeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.case = [9, 2985, 1]
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "result.json"
            cls.result = maker.run(cls.case, path)
            cls.doc = read(path)

    def test_all_splits(self):
        # No symmetry or projection cuts in the reference enumeration.
        for spec in (
            [2, 3, 2],
            [3, 1, 1],
            [3, 3, 3],
            [4, 2, 0],
            [4, 3, 0],
            [5, 1, 1],
            [5, 2, 2],
            [6, 1, 2],
        ):
            m, p, d = spec
            proof = maker.seed(spec, 72)
            maker.traverse(proof, spec, -1)
            report = reader.check(proof, spec, exact=False)
            c = proof["centers"]
            args = proof["bits"], proof["ticks"]
            candidates = list(itertools.product(range(-p, p + 1, 2), repeat=m))
            choices = [
                (evaluate(c, p, v, *args)[0], v) for v in candidates if sum(v) == d
            ]
            winner = tuple(proof["best"])
            self.assertIn(winner, [v for cost, v in choices if cost == min(choices)[0]])
            self.assertEqual(report["stage"], "complete")

    def test_nine(self):
        self.assertEqual(self.doc["best"], [-1, 3, -3, 3, -3, 3, -3, 3, -1])
        lo, hi = self.result["bounds"]
        self.assertTrue(self.result["winner"])
        self.assertTrue(
            Fraction("3.532373358431") < lo <= hi < Fraction("3.532373358432")
        )
        self.assertEqual(
            (self.result["branches"], self.result["leaves"], self.result["cuts"]),
            (56, 2, 1),
        )

    def test_partial_resume(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "result.json"
            args = Path(d) / "case.json"
            save(self.case, args)
            self.assertEqual(maker.run(self.case, path, nodes=0)["stage"], "open")
            seed = path.read_bytes()
            with self.assertRaises(ValueError):
                reader.check(read(path), self.case)
            with self.assertRaises(ValueError):
                maker.run(self.case, path)
            with self.assertRaises(ValueError):
                maker.run([9, 2983, 1], path, resume=True)
            self.assertEqual(seed, path.read_bytes())
            count = 0
            for _ in range(60):
                r = maker.run(self.case, path, resume=True, nodes=11)
                if r["stage"] == "complete":
                    break
                progress = read(path)["tested"]
                self.assertGreater(progress, count)
                count = progress
            self.assertGreater(count, 0)
            self.assertEqual(r, self.result)
            self.assertEqual(read(path), self.doc)
            original = path.read_bytes()
            a = subprocess.check_output(
                [sys.executable, "-BO", maker.__file__, args, path, "--resume"]
            )
            b = subprocess.check_output(
                [sys.executable, "-BO", reader.__file__, args, path]
            )
            self.assertEqual(a, b)
            self.assertIn(b"minimizer", b)
            self.assertEqual(original, path.read_bytes())

    def test_corrupt(self):
        for mutate in (
            lambda x: x["best"].__setitem__(1, 1),
            lambda x: x["best"].__setitem__(2, False),
            lambda x: x["centers"].reverse(),
            lambda x: x["peaks"][1].pop(),
            lambda x: x["peaks"][0].__setitem__(0, 0),
            lambda x: x["grid"].__setitem__(1, 3 << x["bits"]),
            lambda x: x["directions"].pop(),
            lambda x: x["directions"][0].__setitem__(0, True),
            lambda x: x["directions"][1].__setitem__(0, x["directions"][1][0] + 1),
            lambda x: x["directions"].__setitem__(3, [0] * 10),
            lambda x: x["cuts"].clear(),
            lambda x: x["cuts"].append(x["cuts"][0]),
            lambda x: x["cuts"][0].__setitem__(1, 5 << x["bits"]),
            lambda x: x.update(stage="claimed"),
        ):
            proof = deepcopy(self.doc)
            mutate(proof)
            with self.assertRaises(ValueError):
                reader.check(proof, self.case)
        for spec in (
            [3, 1, 0],
            [4, 0, 0],
            [9, 2985, 3],
            [9, 2985, 1.0],
            [9, 2985, True],
            [9, 1, 9],
        ):
            with self.assertRaises(ValueError):
                reader.check(self.doc, spec)
        with self.assertRaises(ValueError):
            reader.check(self.doc, self.case, limit=5)

    def test_malformed_empty_comparisons(self):
        spec = [2, 1, 0]
        original = maker.seed(spec, 72)
        proof = deepcopy(original)
        maker.traverse(proof, spec, -1)
        self.assertEqual(proof["cuts"], [])
        self.assertTrue(reader.check(proof, spec)["winner"])
        for bad in ("", {}, ["abc"], None):
            for item in (original, proof):
                item["cuts"] = bad
                with self.assertRaisesRegex(ValueError, "comparison list"):
                    reader.check(item, spec, partial=True)
            with self.assertRaisesRegex(ValueError, "comparison list"):
                maker.traverse(original, spec, -1)

    def test_signs_and_scalings(self):
        # Scaled, negated rows are still valid certificates.
        proof = deepcopy(self.doc)
        proof["directions"] = [[-3 * x for x in row] for row in proof["directions"]]
        self.assertEqual(reader.check(proof, self.case), self.result)

    def test_inexact_suffix_rows(self):
        # An arbitrary matrix and very crude rows. Take the cap to be exactly
        # the score of the chosen list. No prefix of that list may be cut.
        r = random.Random(2985)
        tested = 0
        for _ in range(150):
            m, p = 5, 9
            w = [r.randrange(-p, p + 1, 2) for _ in range(m)]
            d = sum(w)
            rows = [
                (r.randrange(-100, 101), [r.randrange(-50, 51) for _ in range(m)])
                for _ in range(m + 1)
            ]
            forms = []
            for _ in range(m - 1):
                v = [r.randrange(-9, 10) for _ in range(m)]
                forms.append([*v, -sum(v)])
            score = sample_score(rows, w)
            try:
                filters = reader.directions(rows, m, p, d, forms, score)
            except ValueError as e:
                if str(e) != "zero pivot":
                    raise
                continue
            y = [0] * (m + 1)
            for i, (prior, diag, b, slack, v, hurdle) in enumerate(filters):
                a = maker.dot(prior, w) + b + diag * w[i]
                self.assertLessEqual(abs(a), slack)
                y = [x + a * q for x, q in zip(y, v)]
                self.assertTrue(
                    all(
                        abs(x - z) <= hurdle[j][k]
                        for j, x in enumerate(y)
                        for k, z in enumerate(y)
                    )
                )
            tested += 1
        self.assertGreaterEqual(tested, 140)

    def test_omitted_continuous_peak(self):
        spec = [5, 1, 1]
        doc = maker.seed(spec, 70)
        _, lo, _ = reader.fixed(doc, spec)
        values = samples(doc["centers"], doc["grid"], doc["bits"], doc["ticks"], 1)
        self.assertGreater(
            lo, sample_score(values, doc["best"]) + (1 << doc["ticks"]) // 2
        )

    def test_too_short_prefix(self):
        # A fabricated resume point cannot bypass the final root-to-leaf check.
        spec = [9, 2983, 1]
        doc = maker.seed(spec, 72)
        self.assertEqual(doc["best"], [1, -1, 1, -1, 1, -1, 1, -1, 1])
        doc["next"] = [2983]
        maker.traverse(doc, spec, -1)
        with self.assertRaisesRegex(ValueError, "missing comparison"):
            reader.check(doc, spec)


if __name__ == "__main__":
    unittest.main()
