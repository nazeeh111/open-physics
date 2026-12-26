"""Check the comparison below the shifted-square trial value."""
import gzip
import json
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from runpy import run_path
import subprocess
import sys
import unittest

HERE = Path(__file__).resolve().parent
EX = HERE.parent / "certificate" / "expanded"
SCRIPT = HERE / "signed_trial.py"
SAVED = json.loads((HERE / "interval-signed.json").read_text())


class TrialTests(unittest.TestCase):
    def test_comparisons(self):
        args = [s for r in SAVED["comparisons"] for s in ("--threshold", r["threshold"])]
        out = subprocess.check_output([sys.executable, "-IB", SCRIPT, "--json", *args],
                                      stderr=subprocess.PIPE, text=True)
        self.assertEqual(json.loads(out), SAVED)
        bound = F(SAVED["upper"])
        self.assertLess(bound, F("0.574889738306"))
        self.assertTrue(bound < F(SAVED["finite_upper"]) < F("0.57488973831"))
        lo, hi = map(F, SAVED["strategy_open_interval"])
        self.assertEqual(list(map(F, SAVED["gap_open_interval"])), [bound-hi, bound-lo])
        for row in SAVED["comparisons"]:
            x = F(row["threshold"])
            self.assertTrue(x < lo or x > hi)
            v = ("strictly above" if x < lo else "strictly below" if bound < x
                 else "at most" if x == bound else "unresolved")
            self.assertEqual(row["value"], v)

    def test_denominators(self):
        table = run_path(str(EX / "tables.py"))
        blob = (EX / "projection.json.gz").read_bytes()
        self.assertEqual(sha256(blob).hexdigest(), SAVED["projection_sha256"])
        data = json.loads(gzip.decompress(blob))
        self.assertEqual(data["masses"], [0, 0])
        self.assertEqual(len(data["eigen"]), 489)
        t = data["at"]
        self.assertEqual(F(t, 4*10**12), F(SAVED["trial_score"]))
        # 128 times the five ordinary weights at a=7/32 and a=1/4.
        for i, rates in enumerate(([28, 16, 7, 36, 18], [32, 16, 8, 32, 16])):
            weights = dict(zip(((0, 0), (0, 1), (0, 3), (1, 1), (1, 2)), rates))
            cost = sum(weights[x, y]*abs(c) for (x, y, _, _), _, c in data["eigen"])
            h = F(cost, 8*10**20)
            self.assertEqual(h, F(SAVED["slope_at_corners"][i]))
            self.assertLess(250*h, 11)
        # Clear the two tangent denominators together.
        d, e = table["DIAGONAL"]
        for mode, label in (("PRIMARY", "upper"), ("FINITE", "finite_upper")):
            a, b, c, f, g = table[mode]
            x = 255*(4*(d+a)+c) + 289*b
            y = 255*(4*(e+f)+2*g) + 225*b
            numer = max(7*x+9*y, 8*x+8*y)
            base = 32*4*255*10**60
            z = F(SAVED[label])*4
            self.assertEqual(261*base*z, 250*numer + 11*t*(base//10**12))
            self.assertGreater(z*base, numer)

    def test_reject_changes(self):
        tools = run_path(str(SCRIPT))
        data = tools["P"]["read"]()
        data["eigen"][0][2] += 1
        with self.assertRaises(ArithmeticError):
            tools["rates"](data)
        data["masses"][0] = 1
        with self.assertRaisesRegex(ArithmeticError, "mass"):
            tools["rates"](data)
        with self.assertRaises(ArithmeticError):
            tools["compare"]([10**60]*5)
        for t in ["-1", "1/0", "15%"]:
            r = subprocess.run([sys.executable, "-IB", SCRIPT, "--threshold", t],
                               text=True, capture_output=True)
            self.assertEqual(r.returncode, 2)
            self.assertNotIn("Traceback", r.stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
