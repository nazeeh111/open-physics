#!/usr/bin/env python3
"""Fast tests for the printed numbers, error detection and orientation rules.

These tests do not replace the two coefficient expansions.
"""

import copy
import json
import unittest
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
app = run_path(str(HERE / "check.py"))
result = json.loads((app["P"] / "checks/interval-retained.json").read_text())
cut = Q(result["upper"])


def net_tables(doc):
    a, b = doc["tables"]
    return [tuple(Q(x, rec["scale"]) for x in rec["integers"]) for rec in (a, b)]


def short(doc):
    """Expand each class of coefficients into the two amounts per endpoint."""
    input_table = app["TABLE"]
    first, second = input_table["DIAGONAL"], input_table["PRIMARY"]
    output = []
    for row, param in zip(net_tables(doc), doc["tables"], strict=True):
        a, b, r, s, t, u, v = row
        scale = 4 * 10**60
        rate = Q(1, 10**8)
        left = Q(4 * (first[0] + second[0]) + second[1] + second[2], scale)
        right = Q(4 * (first[1] + second[3]) + second[1] + 2 * second[4], scale)
        left += rate * (4 * (r - a) + s + t)
        right += rate * (4 * (u - b) + s + 2 * v)
        p = Q(param["lambda"])
        output.extend(((7 * left + 9 * right) / 32 - p, (left + right) / 4 - p))
    return output


class Retained(unittest.TestCase):
    def test_corners(self):
        signs = list(map(Q, result["corner_residuals"]))
        self.assertEqual(short(result), signs)
        self.assertEqual(cut, app["CUT"])
        for j, co in enumerate(net_tables(result)):
            lam = (4 * cut, app["ELL"])[j]
            for k, mass in enumerate(app["SPLITS"]):
                self.assertEqual(app["costs"](lam, co, mass), signs[2 * j + k])
        self.assertLess(max(signs), -Q(2, 10**17))

    def test_rounded_entries(self):
        first, second = net_tables(result)
        app["printed"]((first, second), cut, short(result))
        changed = list(first)
        changed[1] -= Q(1, 10**6)
        self.assertGreater(app["costs"](4 * cut, changed, Q(1, 4)), 0)
        with self.assertRaisesRegex(ValueError, "rounded coefficients"):
            app["printed"]((changed, second), cut, short(result))

    def test_trial_sign(self):
        step = json.loads(app["INC"]["pinned"](
            app["INC"]["HERE"] / "steps.json.gz", app["INC"]["DIGEST"]))
        for side in (1, -1):
            example = next(x for x in step["eq"] if x[0][0] == "trial" and x[0][2] == side)
            rule, _ = example
            key = app["CORE"]["checked_key"](rule[1])
            lo, hi = Counter(), Counter()
            for r, z in ((lo, app["KAPPA"] - 1), (hi, app["KAPPA"])):
                app["INC"]["vlin"](r, {"eq": [(rule, 1)], "linear": [0] * 5}, z)
            hi.subtract(lo)
            self.assertEqual({k: v for k, v in hi.items() if v}, {key: -16 * 10**10})

    def test_indices_and_pins(self):
        self.assertFalse(app["distinct"]([1, 1], 3))
        self.assertFalse(app["distinct"]([-1], 3))
        self.assertFalse(app["distinct"]([False], 3))
        data = app["load_data"]()
        self.assertEqual(len(data["ids"]), 13)
        self.assertEqual(sum(map(len, data["rows"])), 112)
        for row, expected in zip(result["tables"], (4 * cut, app["ELL"]), strict=True):
            self.assertEqual(Q(row["lambda"]), expected)
        probe = copy.deepcopy(data)
        probe["ids"][0] = probe["ids"][-1]
        with self.assertRaisesRegex(ValueError, "projected indices"):
            app["center_contribution"](probe, [None] * 38)

    def test_exact_width(self):
        cubic = run_path(str(app["P"] / "checks/strategies.py"))["cubic"]
        left, right = map(Q, result["gap_outward_decimal"])
        self.assertTrue(9 < 16 * (cut - right) < 16 * (cut - left) < 10)
        self.assertLess(cubic(16 * (cut - right)), 0)
        self.assertGreater(cubic(16 * (cut - left)), 0)
        self.assertGreater(Q(result["improvement"]), Q(684, 10**10))


if __name__ == "__main__":
    unittest.main()
