"""Exercise exact replay, ordinary use and fail-closed behavior."""

from copy import deepcopy
from fractions import Fraction as Q
import json
from pathlib import Path
import subprocess
import sys
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from exact import (Field, S, ZERO, ONE, bounds, eye, entry,
                   matrix, norm2, number, prod, psd, read, scaled, sign, t, transpose)
from transfer import Table, price_bound, witness


def invoke(*args, source=None, ok=True):
    run = subprocess.run([sys.executable, "-B", str(HERE), *args],
                         text=True, input=source, capture_output=True)
    if (run.returncode == 0) != ok:
        raise AssertionError((run.returncode, run.stdout, run.stderr))
    return run.stdout if ok else run.stderr


def plane(a, b):
    c = Q(b*b-a*a, b*b+a*a)
    s = Q(2*a*b, b*b+a*a)
    return [[str(c), str(-s)], [str(s), str(c)]]


class Transfers(unittest.TestCase):
    def test_sharp_constant(self):
        from sharp import bracket, display, fixed
        fixed()
        a, b = bracket(1)
        self.assertEqual(display(a, b, 1), ("0.9", "1.0"))
        self.assertEqual(display(Q(".8999"), Q(".9001"), 1), ("0.89", "0.91"))
        for digits in [1, 2, 5, 8, 12, 22]:
            lo, hi = bracket(digits)
            left, right = map(Q, display(lo, hi, digits))
            self.assertTrue(left <= lo < hi <= right)
            self.assertLessEqual(right-left, Q(1, 10**digits))
            self.assertLess(left, Q("0.9673005940362856115696"))
            self.assertGreater(right, Q("0.9673005940362856115695"))

    def test_contacts(self):
        from effects import Contact, LIMITS, root
        from transfer import CHARGE
        self.assertEqual(CHARGE, entry(LIMITS[1][0]))
        self.assertEqual(Contact(0).check(), [[6, 12, 2], [24, 27, 1], [12, 12, 0]])
        self.assertEqual(Contact(1).check(), [[6, 15, 2], [24, 27, 1], [12, 12, 0]])
        for second in range(2):
            with self.assertRaises(ArithmeticError):
                root(second, "1e-30")
        with self.assertRaises(ArithmeticError):
            t = Contact(0)
            t.k = t.k+1
            t.check()

    def test_overlap(self):
        from overlap import EXACT, ROBUST, verify
        self.assertEqual(verify(), [(36, 57, 2), (36, 51, 2)])
        with self.assertRaises(ArithmeticError):
            verify(exact=EXACT.replace(".775", "1.775"))
        with self.assertRaises(ArithmeticError):
            verify(robust=ROBUST.replace(".125", ".115", 1))

    def test_subdivision(self):
        from overlap import Poly, check
        x, y = Poly({(1, 0): 1}), Poly({(0, 1): 1})
        p = (x-Q(1, 2))*(x-Q(1, 2))+(y-Q(1, 2))*(y-Q(1, 2))
        self.assertEqual(check(p.bernstein()), (4, 1))
        with self.assertRaises(ArithmeticError):
            check((p-Q(1, 10000)).bernstein())

    def test_cubic(self):
        self.assertEqual(t*S, 2)
        self.assertEqual(S*S*S, 2*S*S+17*S-2)
        self.assertEqual(entry({"cubic": [3, 1, -2, 5]}), (3+S-2*S*S)/5)
        self.assertEqual(number(-S), "-5.1970424993")
        lo, hi, d = bounds(S, 720)
        self.assertEqual(sign(S-Field(lo, 0, 0, d)), 1)
        self.assertEqual(sign(S-Field(hi, 0, 0, d)), -1)

    def test_singular(self):
        psd(matrix([[1, -1], [-1, 1]], 2, 2), "singular")
        psd(matrix([[0, 0], [0, 1]], 2, 2), "zero")
        for a in ([[0, 1], [1, 0]], [[1, 2], [2, 1]], [[0, 0], [1, 1]]):
            with self.assertRaises(ValueError):
                psd(matrix(a, 2, 2), "invalid")

    def test_cycle_exact(self):
        tab = Table(read(HERE/"cycle.json"))
        report = read(HERE/"cycle-check.json")
        self.assertTrue(tab.commutes)
        self.assertEqual(tab.exact_mismatch(), 0)
        hi = price_bound(tab, matrix(report["price"], 3, 3))
        lo, corrected = witness(tab, [matrix(a, 3, 3) for a in report["rows"]])
        self.assertEqual((lo, hi, corrected), (16, 16, ZERO))
        out = invoke("verify", HERE/"cycle.json", HERE/"cycle-check.json")
        self.assertIn("Certified.", out)

    def test_reverse_and_oblique(self):
        tab = Table(read(HERE/"reverse.json"))
        self.assertEqual(tab.exact_mismatch()/tab.N, ONE/2)
        self.assertIn("[0.0652686719, 0.0652686720]", invoke("test", HERE/"reverse.json"))
        for name in ("reverse", "oblique"):
            out = invoke("verify", HERE/(name+".json"), "-",
                         source=(HERE/(name+"-check.json")).read_text())
            self.assertIn("Certified.", out)
        out = invoke("test", HERE/"oblique.json")
        self.assertIn("do not commute", out)
        self.assertIn("Undecided.", out)

    def test_change_of_basis(self):
        d = {"X0": [[1, 0], [0, 0]], "X1": [[0, 0], [0, 2]],
             "U": [[0, 1], [1, 0]]}
        a = Table(d)
        rot = matrix(plane(1, 2), 2, 2)

        def conjugate(mat):
            x = prod(prod(rot, mat), transpose(rot))
            return [[str(Q(v.a, v.d)) for v in row] for row in x]

        data = {"X0": conjugate(a.data[0]), "X1": conjugate(a.data[1]),
                "U": conjugate(a.u), "basis": plane(1, 2)}
        b = Table(data)
        self.assertEqual((a.M, a.N, a.exact_mismatch()), (b.M, b.N, b.exact_mismatch()))
        self.assertEqual(b.fit(), (ZERO, ONE, True))

    def test_signed(self):
        tab = Table(read(HERE/"signs.json"))
        self.assertFalse(tab.commutes)
        mismatch, bonus = tab.signed()
        self.assertEqual(mismatch, 0)
        self.assertGreater(sign(bonus), 0)
        self.assertIn("Certified.", invoke("test", HERE/"signs.json"))

    def test_perturbation(self):
        base = read(HERE/"reverse.json")
        u = matrix(base["U"], 4, 4)
        r = eye(4)
        t0 = matrix(plane(1, 20000), 2, 2)
        r[1][1:3], r[2][1:3] = t0
        base["U"] = [[str(Q(x.a, x.d)) for x in row] for row in prod(u, r)]
        tab = Table(base)
        self.assertFalse(tab.commutes)
        error, mismatch, covered = tab.fit()
        self.assertTrue(covered)
        # This rotation needs the improved estimate.
        self.assertLess(sign(mismatch*mismatch-((80*3120)**2)*error), 0)
        self.assertIn("perturbation bound", invoke("test", "-", source=json.dumps(base)))

    def test_input_rejections(self):
        for field, value in [("U", [[0]*3]*3), ("basis", []),
                             ("X1", [[1,0,0],[0,0,0],[0,0,0]]),
                             ("U", [[True,0,0],[0,1,0],[0,0,1]]),
                             ("X0", [[0,1,0],[0,0,0],[0,0,1]]),
                             ("other", {}), ("X0", [[1,0,0],[0,"0/0",0],[0,0,1]])]:
            case = read(HERE/"cycle.json")
            case[field] = value
            with self.assertRaises((ValueError, ArithmeticError)):
                Table(case)
        self.assertIn("repeated", invoke("test", "-", source='{"U":[],"U":[]}', ok=False))

    def test_certificate_rejections(self):
        name = HERE/"cycle.json"
        proof = read(HERE/"cycle-check.json")
        for k in ("input", "price", "rows", "unknown", "swap"):
            altered = deepcopy(proof)
            if k == "price":
                altered[k][0][0] = "7.99999999999999999999999"
            elif k == "rows":
                altered[k][0][0][0] = "1.00000000000000000000001"
            elif k == "swap":
                altered["rows"].pop()
            else:
                altered[k] = 0
            self.assertIn("Check failed", invoke("verify", name, "-",
                          source=json.dumps(altered), ok=False))
        self.assertIn("different input", invoke("verify", HERE/"oblique.json",
                                                HERE/"reverse-check.json", ok=False))

    def test_stride_and_transpose(self):
        tab = Table(read(HERE/"oblique.json"))
        # Only B is occupied. Its partner C vanishes, so the cross term is zero.
        a = [scaled(ZERO, eye(tab.n)) for _ in range(4)]
        a[1] = eye(tab.n)
        value, corrected = witness(tab, a)
        self.assertEqual(value, norm2(tab.H[1]))
        from exact import GAMMA
        self.assertEqual(corrected, tab.budget-GAMMA*value+GAMMA*value/(S+1))
        self.assertGreater(sign(value), 0)


if __name__ == "__main__":
    unittest.main()
