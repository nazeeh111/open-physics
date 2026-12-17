"""Fast decision, pin and failure controls. Use interval.py for the full proof."""

from fractions import Fraction
import json
from pathlib import Path
from runpy import run_path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

HERE = Path(__file__).resolve().parent
CERT = HERE.parent / "certificate"
values = run_path(str(HERE / "interval.py"))
primary = run_path(str(CERT / "variational.py"))
strategy = run_path(str(HERE / "strategies.py"))
cubic = strategy["cubic"]
prices = run_path(str(HERE / "reprice.py"))


def run(*args, flags="-IB"):
    return subprocess.run([sys.executable, flags, HERE / "interval.py", *args],
                          capture_output=True, text=True)


class IntervalTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lo, cls.hi = strategy["bracket"]()
        cls.ref = json.loads((CERT / "reference.json").read_bytes())
        cls.upper = prices["EXPECTED"]

    def test_thresholds_on_both_sides_and_at_upper(self):
        # Narrower than the display. Exact substitution determines the side.
        x = (self.lo * 17 + self.hi) / 18
        y = (self.lo + self.hi * 17) / 18
        self.assertLess(cubic(16*x), 0)
        self.assertGreater(cubic(16*y), 0)
        probes = [Fraction(0), x, y, (self.hi + self.upper)/2, self.upper,
                  Fraction(5749, 10000), Fraction(23, 40),
                  self.upper + Fraction(1, 10**80), Fraction(1)]
        decision = values["receipt"](self.lo, self.hi, self.upper, cubic, probes)
        self.assertEqual([row["value"] for row in decision["comparisons"]],
                         ["strictly above", "strictly above", "unresolved", "unresolved",
                          "at most", "strictly below", "strictly below", "strictly below",
                          "strictly below"])
        a, b = map(Fraction, decision["gap_open_interval"])
        left, right = map(Fraction, decision["gap_outward_decimal"])
        self.assertEqual((a,b), (self.upper-self.hi, self.upper-self.lo))
        self.assertTrue(0 <= left <= a < b <= right)
        self.assertLessEqual(right-left, Fraction(2, 10**20))

    def test_printed_lower_prefix_is_truncated(self):
        # An ellipsis asserts that the next digits continue this prefix.
        prefix = values["decimal"](self.lo)
        self.assertEqual(prefix, values["decimal"](self.hi))
        self.assertIn(prefix + r"\ldots", (HERE.parent / "README.md").read_text(encoding="utf-8"))
        self.assertEqual(values["compare"](Fraction(prefix), self.upper, cubic), "strictly above")
        rounded = Fraction("0.57481515620563046789")
        self.assertEqual(values["compare"](rounded, self.upper, cubic), "unresolved")

    def test_decimal_grid_and_cubic(self):
        for k in range(10001):
            x = Fraction(k, 10000)
            lo = Fraction(values["decimal"](x, places=3))
            hi = Fraction(values["decimal"](x, True, places=3))
            self.assertTrue(lo <= x <= hi)
            self.assertLessEqual(hi-lo, Fraction(1, 1000))
            answer = values["compare"](x, self.upper, cubic)
            if x <= self.lo:
                self.assertEqual(answer, "strictly above")
            elif x > self.upper:
                self.assertEqual(answer, "strictly below")
            elif self.hi <= x < self.upper:
                self.assertEqual(answer, "unresolved")

    def test_published_example_is_consistent(self):
        example = json.loads((HERE / "interval-example.json").read_text(encoding="ascii"))
        self.assertEqual(example["certificate_sha256"], self.ref["certificate"])
        self.assertEqual(example["ledger_sha256"], self.ref["ledger"])
        self.assertEqual(example["input_cost"], self.ref["input_cost"])
        targets = [Fraction(r["threshold"]) for r in example["comparisons"]]
        expected = values["receipt"](self.lo, self.hi, self.upper, cubic, targets)
        for key, value in expected.items():
            self.assertEqual(example[key], value, key)

    def test_directions(self):
        self.assertEqual(prices["comparison"](prices["MAIN"]), self.upper)
        self.assertEqual(prices["comparison"](prices["SECOND"]), prices["EXPECTED_SECOND"])
        self.assertLess(self.upper, prices["EXPECTED_SECOND"])
        self.assertLess(prices["EXPECTED_SECOND"], Fraction(self.ref["upper"]))
        r = list(prices["MAIN"])
        r[3] += 1
        self.assertGreater(prices["comparison"](r), self.upper)
        r[2] = -1
        with self.assertRaisesRegex(ValueError, "residual masses"):
            prices["comparison"](r)
        with self.assertRaisesRegex(ValueError, "base upper"):
            prices["refined_upper"](self.upper, self.ref)
        with self.assertRaisesRegex(ValueError, "reference"):
            prices["refined_upper"](Fraction(self.ref["upper"]), dict(self.ref, ledger=""))

    def test_projection_and_digest(self):
        blob = prices["load"](CERT / "variational.json.gz", prices["CERT"])
        rows = prices["mixed_rows"](prices["joint_only"](blob))
        prices["projection"](rows)
        with self.assertRaisesRegex(ValueError, "mixed input count"):
            prices["projection"](rows[:-1])
        for row, vector in rows:
            if row[2] or row[3]:
                vector[0] += 1
                break
        with self.assertRaisesRegex(ValueError, "fourth vector"):
            prices["projection"](rows)
        with self.assertRaisesRegex(ValueError, "file digest"):
            prices["load"](CERT / "ledger.txt.gz", prices["LEDGER"])

    def test_mass_comparison(self):
        bound = primary["mass_upper"]
        d, m, r, scale = 101, 181, 5, 9
        # Exact maximum at endpoint mass 7/32. Vary both
        # the residual and the coefficient order as controls.
        u = bound(d, m, r, scale)
        candidates = [Fraction(d*j+(m+r)*(16-j), 128*scale**2)
                      for j in range(7, 9)]
        self.assertEqual(u, max(candidates))
        self.assertLess(bound(d, m, r-1, scale), u)
        for values in [(m, d, r, scale), (d, m, -1, scale), (d, m, r, 0)]:
            with self.assertRaises(ValueError):
                bound(*values)

    def test_bad_enclosures(self):
        for a, b, u in [(self.hi,self.lo,self.upper), (self.lo,self.hi,self.lo),
                        (Fraction(1,2),self.hi,self.upper)]:
            with self.assertRaises(ValueError):
                values["receipt"](a,b,u,cubic,[])

    def test_quick_mode(self):
        result = run("--inputs-only", "--json")
        self.assertEqual(result.returncode, 0, result.stderr)
        data = json.loads(result.stdout)
        self.assertEqual(data["input_cost"], self.ref["input_cost"])
        self.assertEqual(data["certificate_sha256"], self.ref["certificate"])
        self.assertIn("upper not replayed", data["status"])
        self.assertNotIn("upper", data)
        self.assertNotIn("comparisons", data)

    def test_bad_requests_before_expansion(self):
        for x in ("1/0", "1.0001", "-1", "nan", "1e-2", "2", "1/1/1"):
            r = run("--threshold", x)
            self.assertEqual((r.returncode, r.stdout), (2, ""))
        for r in [run("--inputs-only", "--threshold", "0.57"), run(flags="-IBO")]:
            self.assertEqual((r.returncode, r.stdout), (2, ""))
            self.assertNotIn("Traceback", r.stderr)

    def test_altered_cost_and_file_before_expansion(self):
        with TemporaryDirectory() as name:
            d = Path(name)
            f = d/"variational.json.gz"
            f.write_bytes((CERT/f.name).read_bytes())
            ref = d/"reference.json"
            ref.write_text(json.dumps({**self.ref, "input_cost": self.ref["input_cost"]+1}))
            with self.assertRaisesRegex(ValueError, "cost mismatch"):
                primary["verified_upper"](d)
            ref.write_text(json.dumps(self.ref))
            with f.open("ab") as stream:
                stream.write(b"x")
            with self.assertRaisesRegex(ValueError, "certificate digest"):
                primary["verified_upper"](d)


if __name__ == "__main__":
    unittest.main()
