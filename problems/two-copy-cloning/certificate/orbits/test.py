#!/usr/bin/env python3
"""Small exact checks of the comparison, word insertions and scaling algorithm."""

import copy
from collections import Counter
from fractions import Fraction as Q
import gzip
import json
from pathlib import Path
from random import Random
from runpy import run_path
import subprocess
import sys
import unittest

HERE = Path(__file__).resolve().parent
MAIN = run_path(str(HERE / "check.py"))
SECOND = run_path(str(HERE / "independent.py"))
APP = run_path(str(HERE / "compare.py"))
SCALE = run_path(str(HERE / "scale.py"))
SHORT = SCALE["SHORT"]
INC, OTHER = SHORT["INC"], SHORT["REPLAY"]
DATA = json.loads(gzip.decompress((HERE / "columns.json.gz").read_bytes()))
RECORD = json.loads((HERE.parents[1] / "checks/interval-orbits.json").read_bytes())
PROOF = RECORD["certificate"]
CUT = MAIN["CUT"]


class Orbits(unittest.TestCase):
    def test_strategy_and_interval(self):
        thresholds = [Q(entry["threshold"]) for entry in RECORD["comparisons"]]
        self.assertEqual(APP["compare"](PROOF, thresholds), RECORD)
        self.assertLess(Q(RECORD["gap_outward_decimal"][1]), Q("0.000074502616"))
        self.assertEqual(Q(RECORD["improvement"]), SHORT["CUT"]-CUT)

    def test_thresholds(self):
        thresholds = ["0.57481515620563046788", "0.57481515620563046789",
                      str(CUT-Q(1, 10**20)), str(CUT), "23/40"]
        args = [part for t in thresholds for part in ("--threshold", t)]
        raw = subprocess.check_output([sys.executable, "-IB", str(HERE / "compare.py"),
                                       "--tables", "--json", *args])
        statuses = [row["value"] for row in json.loads(raw)["comparisons"]]
        self.assertEqual(statuses, ["strictly above", "unresolved", "unresolved",
                                    "strictly below", "strictly below"])

    def test_prior_and_shapes(self):
        base, fees = MAIN["previous"](SHORT, HERE.parents[1], HERE / "base.json.gz")
        self.assertEqual([len(z) for z in base], [6276, 548])
        self.assertTrue(all(t > 0 for t in fees))
        MAIN["structure"](DATA)
        self.assertEqual(sum(len(m[0]) for _, _, m in DATA["blocks"]), 90)
        self.assertEqual(len(DATA["eq"]), 2281)
        with self.assertRaisesRegex(ValueError, "previous coefficient"):
            MAIN["previous"](SHORT, HERE.parents[1], HERE / "columns.json.gz")

    def test_changed_comparison(self):
        for name, field in [("tables", "integers"), ("slope", "ceilings")]:
            copy_ = copy.deepcopy(PROOF)
            part = copy_[name][0] if name == "tables" else copy_[name]
            part[field][0] += part["scale"] if field == "integers" else 1
            with self.assertRaisesRegex(ValueError, "rounding|endpoint sign"):
                APP["arithmetic"](copy_)
        copy_ = copy.deepcopy(PROOF)
        copy_["tables"].reverse()
        with self.assertRaisesRegex(ValueError, "levels"):
            APP["arithmetic"](copy_)

    def test_all_five_letter_rules(self):
        rows = [(r, y) for r, y in DATA["eq"] if r[0] == "skew" and len(r[2]+r[3]) == 5]
        self.assertEqual(len(rows), 104)
        for rule, y in rows:
            _, anchor, p, q = rule
            w = p+q
            self.assertFalse(p and q)
            self.assertEqual([w[0]//16, w[-1]//16], [anchor]*2)
            self.assertEqual(INC["C"]["charge"](tuple(w)), 0)
            out = Counter()
            items = [(rule, y)]
            INC["vlin"](out, {"eq": items, "linear": [0]*5}, int(SHORT["E"]*SHORT["ELL"]))
            direct = OTHER["weights"](items, 4*CUT)
            for k in set(direct) | set(out):
                self.assertEqual(direct[k]*10**22, out[k])
                if out[k]:
                    self.assertLessEqual(len(k[2])+len(k[3]), 4)

    def test_two_expansions_on_every_orbit_type(self):
        for tag, rows, matrix in DATA["blocks"]:
            # A different rank-one square built from four rows of each matrix.
            use = sorted({0, len(rows)//3, len(rows)//2, len(rows)-1})
            block = [tag, [rows[i] for i in use], [[matrix[i][0]] for i in use]]
            data = {"blocks": [block], "eq": []}
            f, g = MAIN["contributions"](SHORT, data)
            old = OTHER["old"]
            plain = lambda u, v: SECOND["physical"](old, u, v)
            direct = SECOND["squares"](data, plain, old["checked_row"])
            self.assertFalse(g)
            for k in set(f) | set(direct):
                self.assertEqual(f[k]*1296*10**23, direct[k]*SHORT["SCALE"])

    def test_forbidden_rows(self):
        bad = [(["skew", 0, [20], []], 1), (["trial", [0, 0, [], []], 0], 1),
               (["skew", 1, [4, 20, 4, 20, 4], []], 1), (["diff", [0, 0, [], []], -1], 1),
               (["eig", [0, 0, [], []]], True), (["other"], 2)]
        for rule in bad:
            with self.assertRaises(ValueError):
                MAIN["contributions"](SHORT, {"eq": [rule], "blocks": []})
        for descriptor, a in [([[0, [20, 4, 20], []], 0, 0], 1),
                              ([[0, [17], []], 0, 0], 1),
                              ([[0, [], []], 2, 4], 1),
                              ([[0, [], []], 1, 0], True)]:
            data = {"eq": [], "blocks": [["orbit", [descriptor], [[a]]]]}
            with self.assertRaises(ValueError):
                MAIN["contributions"](SHORT, data)

    def test_multiplier_against_all_signs(self):
        # For tiny inputs explicitly intersect all 2^n choices of signs.
        random = Random(314159)
        for _ in range(125):
            n = random.randint(1, 6)
            terms = [(0, 1, (j,), ()) for j in range(n)]
            u, v = [{k: random.randint(-5, 5) for k in terms} for _ in range(2)]
            u[SCALE["A"]], v[SCALE["A"]] = random.randint(-3, 3), random.randint(-3, 3)
            const = random.randint(-50, 0)
            all_lines = []
            for mask in range(1 << n):
                def evaluate(data):
                    return data[SCALE["A"]]+sum(data[k]*(1 if mask >> i & 1 else -1)
                                                  for i, k in enumerate(terms))
                all_lines.append((const+evaluate(u), evaluate(v)))
            left = [Q(-c, d) for c, d in all_lines if d < 0]+[Q(0)]
            right = [Q(-c, d) for c, d in all_lines if d > 0]
            valid = all(d or c < 0 for c, d in all_lines)
            expect = None
            if valid and (not right or max(left) < min(right)):
                expect = max(left), min(right, default=None)
            path = SCALE["lines"](u, v, {(0, 0): 1, (0, 1): 1}, const)
            self.assertEqual(SCALE["feasible"]([path]), expect)

    def test_scale_units(self):
        u, v = SCALE["A"], SCALE["B"]
        f, t = Counter({u: -10**19}), Counter({v: 3*10**19})
        x, y = MAIN["scaled"]((f, t))
        self.assertEqual((x[u], y[v]), (-9999995761800000000, 29999987285400000000))
        with self.assertRaisesRegex(ValueError, "comparison units"):
            MAIN["scaled"]((Counter({u: 1}), t))

    def test_grid_search(self):
        search = SCALE["first_on_grid"]
        random = Random(1917)
        # Compare with a literal scan, including empty grids, open right
        # endpoints, unsuccessful probes and hints outside the range.
        for _ in range(256):
            places = random.randrange(4)
            d = 10**places
            x, y = sorted((Q(random.randrange(101), 100), Q(random.randrange(101), 100)))
            pivot = Q(random.randrange(101), 100)
            hint = Q(random.randrange(-20, 121), 100)

            def probe(t):
                self.assertTrue(x <= t < y)
                return {"at": t} if t >= pivot else None

            want = next((Q(n, d) for n in range(d+1) if x <= Q(n, d) < y and Q(n, d) >= pivot),
                        None)
            got = search(probe, places, x, y, hint)
            if want is None:
                self.assertIsNone(got)
            else:
                self.assertEqual((Q(got[0]), got[1]), (want, probe(want)))

    def test_simple_multiplier(self):
        simple = SCALE["simple"]
        self.assertEqual(simple(Q(1), None), "2")
        self.assertEqual(simple(Q(0), Q(1, 10)), "0.05")
        self.assertEqual(simple(Q(".999999576171"), Q(".999999576186")), "0.99999957618")
        self.assertRaises(ValueError, simple, Q(1), Q(1))
        self.assertEqual(simple(Q("0.009"), Q("0.011")), "0.01")

    def test_open_interval(self):
        self.assertIsNone(SCALE["feasible"]([[(2, -1)], [(-2, 1)]]))
        self.assertIsNone(SCALE["feasible"]([[(0, 0)]]))
        self.assertEqual(SCALE["feasible"]([[(-1, 0), (2, -1)]]), (2, None))
        self.assertEqual(SCALE["feasible"]([[(3, -5)], [(-7, 10)]]), (Q(3, 5), Q(7, 10)))


if __name__ == "__main__":
    unittest.main()
