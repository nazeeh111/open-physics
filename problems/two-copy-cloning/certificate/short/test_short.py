#!/usr/bin/env python3
"""Small checks on the two endpoints, the word rules and rejection of errors."""

import copy
import io
import json
import unittest
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
app = run_path(str(HERE / "check.py"))
INC = app["INC"]
CORE = INC["C"]
REPLAY = app["REPLAY"]
P = app["P"]
data = json.loads((P / "checks/interval-short.json").read_text())
H = Q(data["tangent"])
cut = Q(data["upper"])
rules = app["adjustments"]()


def residual(row, mass):
    """Use a common integer denominator for the full residual."""
    u, v = H.numerator, H.denominator
    a, b = mass, 16-mass
    d, e, f, g, m, n, r = row["integers"]
    normalizer = row["scale"]*128*u*v
    head = u*v*(4*(a*(d+f)+b*(e+n))+m*a+2*b*r)
    return Q(head+(u*u*a+v*v*b)*g, normalizer)-Q(row["lambda"])


class Short(unittest.TestCase):
    def test_printed(self):
        self.assertEqual(cut, app["CUT"])
        self.assertEqual(H, app["H"])
        self.assertTrue(data["upper_strict"])
        rows = data["tables"]
        actual = [residual(row, a) for row in rows for a in (7, 8)]
        self.assertEqual(actual, list(map(Q, data["corner_residuals"])))
        self.assertEqual(app["corners"](rows), data["corner_residuals"])
        self.assertLess(max(actual), -Q(12, 10**18))
        self.assertEqual(Q(data["previous_upper"])-cut, Q(data["improvement"]))
        top, bottom = app["PRINTED"][0]
        self.assertEqual(Q(top+bottom, 4*10**20)-4*cut, -Q(5058, 4*10**20))

    def test_cubic_interval(self):
        polynomial = run_path(str(P / "checks/strategies.py"))["cubic"]
        left, right = map(Q, data["gap_outward_decimal"])
        self.assertLess(9, 16*(cut-right))
        self.assertLess(16*(cut-left), 10)
        self.assertLess(polynomial(16*(cut-right)), 0)
        self.assertGreater(polynomial(16*(cut-left)), 0)
        self.assertLess(right-left, Q(2, 10**20))

    def test_negative_controls(self):
        broken = copy.deepcopy(data["tables"])
        broken[0]["integers"][0] += broken[0]["scale"]//10**14
        self.assertGreater(residual(broken[0], 8), 0)
        with self.assertRaisesRegex(ValueError, "displayed bounds"):
            app["corners"](broken)
        with self.assertRaisesRegex(ValueError, "level"):
            app["corners"](data["tables"][::-1])
        with self.assertRaisesRegex(ValueError, "locality"):
            REPLAY["weights"]([(["skew", 0, [20], []], 1)], 4*cut)
        with self.assertRaisesRegex(ValueError, "side"):
            REPLAY["weights"]([(["trial", [0, 1, [], []], 0], 1)], 4*cut)
        with self.assertRaisesRegex(ValueError, "short list"):
            app["tail"](dict(zip((INC["A0"], INC["A1"]), app["TABLE"]["DIAGONAL"])))

    def test_both_orientations(self):
        by_kind = {}
        for rule, multiplier in rules:
            tag = rule[0], rule[-1] if rule[0] == "trial" else None
            by_kind.setdefault(tag, (rule, multiplier))
        self.assertEqual(len(by_kind), 5)
        for rule, multiplier in by_kind.values():
            small = [(rule, multiplier)]
            for z in (4*cut, app["ELL"]):
                direct = Counter()
                INC["vlin"](direct, {"eq": small, "linear": [0]*5}, app["E"]*z)
                other = REPLAY["weights"](small, z)
                self.assertTrue(any(direct.values()))
                for k in set(direct) | set(other):
                    self.assertEqual(direct[k], other[k]*10**22)

    def test_derivative_length(self):
        keys = [tuple(c) for c in ([0, 0, (), (17, 36, 17, 36)],
                                   [0, 1, (33,), ()])]
        keys.extend([CORE["checked_key"](row[1]) for row, _ in rules if row[0] == "diff"][:30])
        seen = 0
        for tag in keys:
            for eq in CORE["derivatives"](tag):
                seen += 1
                for new in eq:
                    self.assertEqual(len(new[2])+len(new[3]), len(tag[2])+len(tag[3]))
        self.assertGreater(seen, 0)

    def test_pinned_reader(self):
        stream = io.BytesIO(b" "*524285 + b'[[1,2,3,4],[5]]')
        reader = app["SRC"]["Reader"](stream)
        reader.take(" "*524285)
        self.assertEqual(reader.item(), [[1, 2, 3, 4], [5]])
        with self.assertRaisesRegex(ValueError, "truncated source"):
            reader.take("]")


if __name__ == "__main__":
    unittest.main()
