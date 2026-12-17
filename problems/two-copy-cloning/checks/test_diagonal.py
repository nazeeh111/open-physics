#!/usr/bin/env python3
"""Controls for integer diagonal subtraction and the interval user interface."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory
from io import BytesIO
import subprocess
import unittest
import json

DIR = Path(__file__).resolve().parent
d = run_path(str(DIR / "diagonal.py"))
p = run_path(str(DIR / "reprice.py"))
v = run_path(str(DIR / "interval.py"))
s = run_path(str(DIR / "strategies.py"))


def block(rows, diag):
    return (list(range(len(rows))), rows, [(k, 1) for k in diag])


def binary(data):
    f = BytesIO()
    d["stream"](data, f)
    return f.getvalue()


class DiagonalTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.folder = TemporaryDirectory()
        cls.addClassCleanup(cls.folder.cleanup)
        cls.exe = Path(cls.folder.name)/"diagonal"
        d["compile_cpp"](cls.exe)

    def test_small(self):
        # FF^t - diag(5,-4) = [[95,50],[50,129]].
        test = binary([block([[10, 0], [5, 10]], [5, -4])])
        for args, pivot in [([], 93), (["--reverse"], 73)]:
            proc = subprocess.run([self.exe, *args], input=test, capture_output=True)
            self.assertEqual(proc.returncode, 0)
            self.assertIn(("minimum pivot "+str(pivot)).encode(), proc.stdout)

    def test_indefinite(self):
        for rows, diag, error in [
                ([[10, 0], [9, 0]], [1, 1], "nonpositive pivot"),
                ([[1]], [1], "nonpositive diagonal"),
                ([[1 << 44]], [0], "factor range"),
                ([[1, 2], [1, 2]], [0, 0], "nonpositive pivot")]:
            proc = subprocess.run([self.exe], input=binary([block(rows, diag)]),
                                  capture_output=True)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn(error.encode(), proc.stderr)

    def test_mixed_signs_and_floor(self):
        # Gram diagonal entries are 200 and 269. The off-diagonal is -70.
        data = block([[10, 10], [10, -17]], [0, 120])
        proc = subprocess.run([self.exe], input=binary([data]), capture_output=True)
        self.assertEqual(proc.returncode, 0)
        # The first pivot is 198. The second is 267 - trunc(4900/198) - 1.
        self.assertIn(b"minimum pivot 198", proc.stdout)
        neg = block([[10, 0, 0], [2, 10, 0], [-2, 1, 12]], [0, 0, 0])
        self.assertEqual(subprocess.run([self.exe], input=binary([neg]),
                                        capture_output=True).returncode, 0)

    def test_stream(self):
        good = binary([block([[1000]], [0])])
        for raw, error in [(good[:-1], "short word"), (good+b"x", "trailing bytes"),
                           (d["encoded"]([4097]), "matrix size")]:
            proc = subprocess.run([self.exe], input=raw, capture_output=True)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn(error.encode(), proc.stderr)

    def test_large_entry(self):
        high = 1 << 40
        proc = subprocess.run([self.exe], input=binary([block([[high]], [0])]),
                              capture_output=True)
        self.assertEqual(proc.returncode, 0)
        self.assertIn(b"shift 21 minimum pivot 576460752303423487", proc.stdout)

    def test_scalar(self):
        self.assertEqual(d["axis_frame"](), (1, 1, 3, 1))
        x = d["compare"](p["MAIN"], d["DEBITS"])
        y = d["compare"](p["SECOND"], d["DEBITS"])
        self.assertEqual((x, y), (d["UPPER"], d["SECOND"]))
        self.assertLess(x, y)
        self.assertLess(y, F(5748993, 10**7))
        self.assertLess(F(57489925, 10**8), x)
        with self.assertRaisesRegex(ValueError, "order"):
            d["compare"](p["MAIN"], (0, 10**27))
        with self.assertRaisesRegex(ValueError, "preceding upper"):
            d["revised"](F(1))
        with self.assertRaisesRegex(ValueError, "digest"):
            d["read"](DIR/"diagonal.json.gz", "0"*64)
        one = [(0, [], []), 0, 1]
        with self.assertRaisesRegex(ValueError, "exchange parity"):
            d["frame"]([([one], [[1]], [(1, 1)])])

    def test_example(self):
        sample = json.loads((DIR/"interval-diagonal.json").read_text())
        self.assertEqual(sample["status"], "recomputed from signed coefficient ledger")
        self.assertEqual(sample["diagonal_sha256"], d["PAYMENTS"])
        self.assertEqual(sample["ledger_sha256"], p["LEDGER"])
        self.assertEqual(sample["certificate_sha256"], p["CERT"])
        lo, hi = s["bracket"]()
        targets = [F(x["threshold"]) for x in sample["comparisons"]]
        proof = v["receipt"](lo, hi, d["UPPER"], s["cubic"], targets)
        for key, val in proof.items():
            if key != "status":
                self.assertEqual(sample[key], val)
        self.assertEqual(len(targets), 10)
        self.assertEqual(proof["gap_outward_decimal"],
                         ["0.00008412756976888514", "0.00008412756976888515"])


if __name__ == "__main__":
    unittest.main()
