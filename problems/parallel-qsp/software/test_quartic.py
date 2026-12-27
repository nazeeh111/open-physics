"""Negative tests and exact controls for the closed-form optimizer."""
import copy
import json
import tempfile
import unittest
from fractions import Fraction as Q
from pathlib import Path

from quartic import make, optimize
from quartic_check import number, read, report_json, verify


class Quartic(unittest.TestCase):
    def test_known_square(self):
        # K^2=(3+2 sqrt(2))^2=17+12 sqrt(2).
        for m in [1, 2, 13, 10**18+1]:
            x = [m, 4, -4, 1]
            r = verify(x, optimize(x))
            lo, hi = r["direct_A"]
            self.assertLess((lo-17)**2, 288)
            self.assertGreater((hi-17)**2, 288)
            self.assertEqual(r["word_A"], 9)
            self.assertEqual(r["direct_depth"], (2 if m%2 else 1)*m)
            self.assertEqual(r["direct_trials"], 85142057)
            self.assertEqual(r["word_trials"], 5976180)

    def test_both_branches_and_touches(self):
        for terms in [[2, 4, 1], [1, 2, 1], [1, 0, 0], [1, 3, 0]]:
            x = [3]+terms
            r = verify(x, optimize(x))
            self.assertEqual(r["direct_A"], (1, 1))
            self.assertEqual(r["word_A"], 1)
        r = verify(x, optimize(x))
        self.assertEqual(r["direct_depth"], 6)
        self.assertEqual(r["direct_queries"], 9*73780)
        r = verify([3, 1, 0, 0], optimize([3, 1, 0, 0]))
        self.assertEqual(r["direct_depth"], 3)
        self.assertEqual(r["word_W"], (4, 4))
        self.assertEqual(r["direct_queries"], 6*73780)

    def test_external_binding(self):
        x = [9, 7, -1, 2]
        proof = optimize(x)
        for k in range(4):
            y = x[:]
            y[k] += 1
            with self.assertRaises(ValueError):
                verify(y, proof)
        proof["input"][0] = True
        with self.assertRaises(ValueError):
            verify(x, proof)
        with tempfile.TemporaryDirectory() as z:
            p = Path(z)/"proof.json"
            p.write_text('{"x":2,"x":7}')
            with self.assertRaises(ValueError):
                read(p)

    def test_whole_line(self):
        for args in [[1, 1, -3, 1], [1, 1, 2, -1], [1, 0, 1, 0],
                     [0, 1, 0, 0], [2.0, 1, 0, 0], [True, 1, 0, 0],
                     [1, "1/0", 1, 0], [1, 1, "1.0", 0]]:
            with self.assertRaises(ValueError):
                optimize(args)

    def test_modified_radical_or_words(self):
        for x in [[12, 3, -1, 1], [12, 3, 5, 1]]:
            d = optimize(x)
            for k in d["roots"]:
                u = copy.deepcopy(d)
                u["roots"][k] = ["0", "0"]
                with self.assertRaises(ValueError):
                    verify(x, u)
            for k in range(3):
                u = copy.deepcopy(d)
                u["words"][k] = str(Q(u["words"][k])+Q(1, 2**160))
                with self.assertRaises(ValueError):
                    verify(x, u)
            u = copy.deepcopy(d)
            u["mode"] = "centered" if d["mode"] == "opposite" else "opposite"
            with self.assertRaises(ValueError):
                verify(x, u)

    def test_close_roots(self):
        for s in (-1, 0, 1):
            x = [123, "1/9", str(Q(2, 3)+Q(s, 2**95)), 1]
            proof = optimize(x, 128)
            self.assertEqual(proof["mode"], "centered" if s > 0 else "opposite")
            verify(x, proof, 128)

    def test_large_reports(self):
        with tempfile.TemporaryDirectory() as d:
            for i, t in enumerate((10**127, 10**550, 10**1500)):
                x = [3, 1, 1, t]
                p = Path(d)/str(i)
                a = make(x, p)
                b = verify(x, read(p))
                self.assertEqual(a, b)
                r = json.loads(report_json(b))
                self.assertEqual(tuple(map(number, r["direct_A"])), a["direct_A"])
                self.assertEqual(number(r["direct_queries"]), a["direct_queries"])
            x = [hex(2**15000), 1, 1, "0x12345/0x8"]
            p = optimize(x)
            a = verify(x, json.loads(json.dumps(p)))
            self.assertEqual(number(json.loads(report_json(a))["degree"]), 4*2**15000)

    def test_resume(self):
        with tempfile.TemporaryDirectory() as z:
            p = Path(z)/"proof.json"
            x = [8, 4, 1, 3]
            a = make(x, p)
            raw = p.read_bytes()
            self.assertEqual(a, make(x, p, resume=True))
            self.assertEqual(p.read_bytes(), raw)
            with self.assertRaises(ValueError):
                make(x, p)
            with self.assertRaises(ValueError):
                make([9]+x[1:], p, resume=True)
            d = read(p)
            d["roots"]["price"] = [1, 1]
            p.write_text(json.dumps(d))
            with self.assertRaises(ValueError):
                make(x, p, resume=True)


if __name__ == "__main__":
    unittest.main()
