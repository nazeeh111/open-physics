"""Regression tests for the two output forms of Lean's #print axioms."""
import contextlib
import io
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from verify import check_lean_log


class ReportTests(unittest.TestCase):
    zero = "info: ./PlaquetteInverse.lean:95:0: 'PlaquetteInverse.central_cancellation' does not depend on any axioms"
    std = "'WardAcceptance.analytic' depends on axioms: [propext, Classical.choice, Quot.sound]"

    def test_accepts_both_forms(self):
        with contextlib.redirect_stdout(io.StringIO()):
            check_lean_log(self.zero + "\n" + self.std + "\n", 2)

    def test_rejects_invalid_audits(self):
        for bad in (self.zero, self.zero + "\n" + self.zero,
                    self.zero + "\n" + self.std.replace("propext", "newAxiom"),
                    self.zero + "\n" + self.std.replace("propext", "sorryAx"),
                    self.zero + " invalid\n" + self.std,
                    self.zero + "\n" + self.std + "\nwarning: diagnostic"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                check_lean_log(bad, 2)


if __name__ == "__main__":
    unittest.main()
