"""Check interval reporting separately from the large shifted-square calculations."""
from fractions import Fraction as Q
import gzip
from hashlib import sha256
import json
from pathlib import Path
from runpy import run_path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parent
EX = ROOT.parent / "certificate" / "expanded"
UPPER = Q(718612173, 1250000000)


def call(*args):
    return subprocess.run([sys.executable, "-IB", ROOT / "interval.py",
                           "--projected", "--json", *args], capture_output=True, text=True)


def cube(p):
    s = 16*p - 4
    return s**3 - 2*s**2 - 17*s + 2


class ProjectedIntervalTests(unittest.TestCase):
    def test_modes(self):
        for args in [("--diagonal",), ("--extended",), ("--inputs-only", "--from-ledger"),
                     ("--inputs-only", "--threshold", "0.57"), ("--threshold", "1/0")]:
            with self.subTest(args=args):
                result = call(*args)
                self.assertEqual((result.returncode, result.stdout), (2, ""))
                self.assertNotIn("Traceback", result.stderr)
        with self.assertRaisesRegex(ValueError, "one certificate"):
            run_path(str(ROOT / "interval.py"))["calculate"](
                False, [], diagonal=True, projected=True)

    def test_quick(self):
        result = call("--inputs-only")
        self.assertEqual(result.returncode, 0, result.stderr)
        data = json.loads(result.stdout)
        self.assertIn("upper not replayed", data["status"])
        self.assertEqual(data["labels"], 640017)
        self.assertEqual(data["input_cost"], 38587276798409686860636160000)
        for name in ("ledger_sha256", "upper", "comparisons", "gap_outward_decimal"):
            self.assertNotIn(name, data)
        self.check_digests(data)

    def check_digests(self, data):
        for name, file in (("certificate", "factors"), ("diagonal", "debits"),
                           ("projection", "projection")):
            blob = (EX / (file + ".json.gz")).read_bytes()
            self.assertEqual(sha256(blob).hexdigest(), data[name + "_sha256"])

    def test_strict_endpoint(self):
        compare = run_path(str(ROOT / "interval.py"))["compare"]
        def cubic(t):
            return t**3 - 14*t**2 + 47*t - 26
        self.assertEqual(compare(UPPER, UPPER, cubic), "at most")
        self.assertEqual(compare(UPPER, UPPER, cubic, True), "strictly below")
        self.assertEqual(compare(UPPER-Q(1, 10**50), UPPER, cubic, True), "unresolved")

    def test_published_receipt(self):
        data = json.loads((ROOT / "interval-projected.json").read_bytes())
        self.assertEqual(data["status"], "recomputed bounds")
        self.check_digests(data)
        signed = gzip.decompress((EX / "ledger.txt.gz").read_bytes())
        self.assertEqual(sha256(signed).hexdigest(), data["ledger_sha256"])
        self.assertEqual(Q(data["upper"]), UPPER)
        self.assertTrue(data["upper_strict"] is True)
        n = run_path(str(EX / "projection.py"))["TARGET"]
        self.assertEqual(Q(n, 4*10**12), UPPER)
        earlier = json.loads((ROOT / "interval-extended.json").read_bytes())
        self.assertLess(UPPER, Q(earlier["upper"]))
        self.assertEqual(data["strategy_open_interval"], earlier["strategy_open_interval"])
        lo, hi = map(Q, data["strategy_open_interval"])
        self.assertTrue(5 < 16*lo-4 < 16*hi-4 < 6 and cube(lo) < 0 < cube(hi))
        self.assertEqual(list(map(Q, data["gap_open_interval"])), [UPPER-hi, UPPER-lo])
        left, right = map(Q, data["gap_outward_decimal"])
        self.assertTrue(0 < left <= UPPER-hi < UPPER-lo <= right < Q("0.0000745822"))
        self.assertEqual(right-left, Q(1, 10**20))
        self.assertTrue(0 <= Q(data["upper_rounded_up"])-UPPER < Q(1, 10**20))
        for text in data["gap_outward_decimal"]:
            self.assertIn(text, (ROOT.parent / "README.md").read_text(encoding="utf-8"))

        # The last two inputs differ beyond forty decimal places.
        targets = [Q(r["threshold"]) for r in data["comparisons"]]
        self.assertEqual(len(targets), 14)
        self.assertEqual(targets[3], UPPER)
        self.assertEqual(targets[6], Q(earlier["upper"]))
        self.assertTrue(0 < targets[-1]-targets[-2] < Q(1, 10**40))
        self.assertTrue(cube(targets[-2]) < 0 < cube(targets[-1]))
        for p, row in zip(targets, data["comparisons"], strict=True):
            self.assertTrue(5 < 16*p-4 < 6)
            ans = ("strictly above" if cube(p) < 0 else "strictly below" if p >= UPPER
                   else "unresolved")
            self.assertEqual(ans, row["value"], row)


if __name__ == "__main__":
    unittest.main(verbosity=2)
