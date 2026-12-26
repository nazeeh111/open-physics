"""Regression checks of the finite-length comparison and the sharper mass floor."""
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
from runpy import run_path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

HERE = Path(__file__).resolve().parent
SCRIPT = HERE / "commutators.py"
EX = HERE.parent / "certificate" / "expanded"
SAVED = json.loads((HERE / "interval-commuting.json").read_text())


class CommutatorTests(unittest.TestCase):
    def test_receipt(self):
        args = [s for r in SAVED["comparisons"] for s in ("--threshold", r["threshold"])]
        out = subprocess.check_output([sys.executable, "-IB", SCRIPT,
                                       "--tables-only", "--json", *args],
                                      stderr=subprocess.PIPE, text=True)
        data = json.loads(out)
        self.assertTrue(SAVED["input_sizes_checked"])
        self.assertEqual(data, {**SAVED, "input_sizes_checked": False})
        for key, sha in SAVED["input_sha256"].items():
            self.assertEqual(hashlib.sha256((EX/(key+".json.gz")).read_bytes()).hexdigest(), sha)
        lo, hi = map(F, data["strategy_open_interval"])
        bound = F(data["upper"])
        self.assertTrue(lo < hi < bound < F(data["signed_upper"]))
        self.assertEqual(list(map(F, data["gap_open_interval"])), [bound-hi, bound-lo])
        left, right = map(F, data["gap_outward_decimal"])
        self.assertTrue(left <= bound-hi < bound-lo <= right)
        self.assertEqual(right-left, F(1, 10**20))
        for row in data["comparisons"]:
            p = F(row["threshold"])
            self.assertFalse(lo <= p <= hi)
            label = ("strictly above" if p < lo else "strictly below" if p > bound
                     else "at most" if p == bound else "unresolved")
            self.assertEqual(row["value"], label)
        self.assertEqual([r["length_power_of_two"] for r in data["word_bounds"]],
                         [16480, 340160, 340000160])
        for row in data["word_bounds"]:
            self.assertEqual(F(row["upper"])-bound, F(1, 4*row["k"]**2))
        self.assertEqual(F(data["upper_rounded_up"]), F("0.57488973830423836615"))

    def test_integer_prices(self):
        # Independent common denominator for the five charges.
        b = run_path(str(EX/"tables.py"))
        x, y, u, v, w = b["PRIMARY"]
        a, c = b["DIAGONAL"]
        def price(t):
            z = 10000-t
            n = 255*(4*t*(a+x)+4*z*(c+v)+t*u+2*z*w)+(289*t+225*z)*y
            return F(n, 255*80000*10**60)
        p, q = price(4379), price(5000)
        self.assertGreater(p, q)
        self.assertEqual(p, F(SAVED["residual_price"]))
        self.assertEqual((250*p+11*b["Q"])/(4*261), F(SAVED["upper"]))
        self.assertGreater(price(4375), p)
        # A stronger, invalid rounding up of the mass to 0.219 fails here.
        def slack(t):
            return 2*(F("2.299558")-1-F(8, 9))*(F(1, 2)-t)-F(369, 350)*t
        self.assertEqual(slack(F(4379, 20000)), F(393817, 315000000000))
        self.assertLess(slack(F("0.219")), 0)

    def test_error_budgets(self):
        costs = [2*r*s+r+2*(2*s+1)+2 for r in range(17) for s in range(17-r)]
        self.assertEqual(max(costs), 173)
        self.assertLess(max(costs), 400)
        self.assertLess(F(41, 80)+F(1, 5), F(4, 5))
        self.assertGreater(F(5, 396), F(1, 80))
        self.assertGreater(F(3, 128), F(1, 80))
        self.assertGreater(168, 80*F(51, 50)*F(101, 50))
        self.assertGreater(340*F(2, 3)-2, 224)

    def test_reject_changes(self):
        code = run_path(str(SCRIPT))
        with TemporaryDirectory() as folder:
            for key in SAVED["input_sha256"]:
                (Path(folder)/(key+".json.gz")).write_bytes(b"changed")
                with self.assertRaisesRegex(ValueError, "unexpected input"):
                    code["read"](Path(folder), key)
        for val in ["1/0", "1.1", "-1", "58%"]:
            proc = subprocess.run([sys.executable, "-IB", SCRIPT, "--threshold", val],
                                  capture_output=True)
            self.assertEqual(proc.returncode, 2)
            self.assertFalse(proc.stdout)
        bad = subprocess.run([sys.executable, "-IBO", SCRIPT, "--tables-only"],
                             capture_output=True)
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn(b"assertions required", bad.stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
