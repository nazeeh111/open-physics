"""Exact checks independent of the grouping choice."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from unittest import TestCase
from subprocess import run
import sys
import json

import ratio_bench as bench
from ratio_check import ident, read, rows, verify
from ratio_split import construct, label, write_checked


class RatioProofs(TestCase):
    def test_small_random(self):
        rng = Random(152527)
        for _ in range(64):
            # Distinct positions, odd and even total degree, repeated roots,
            # vertical fibers and coordinates outside [-1,1].
            sites = rng.sample([(a, h) for a in range(-6, 7)
                                for h in (0, 1, 5) if a or h != 1], rng.randrange(2, 7))
            doc = {"k": 2, "types": [[str(Q(a, 4)), str(Q(12+a*a+h)), rng.randrange(1, 4)]
                                      for a, h in sites]}
            table = rows(doc)
            masses = [s[2] for s in table]
            def norm(counts):
                return max(prod(((x-a)**2+b)**j for (a,b,_), j in zip(table, counts, strict=True))
                           for x in (-1,1))
            true = min(norm(v)*norm([m-k for m,k in zip(masses,v,strict=True)])/norm(masses)
                       for v in product(*(range(m+1) for m in masses)) if sum(v) == sum(masses)//2)
            # Mixed-radix scores isolate every row, hence exactness.
            precise = [prod(m+1 for m in masses[:i]) for i in range(len(masses))]
            for hints in (precise, [rng.randrange(-3, 4) for _ in masses], [0]*len(masses)):
                claim, out = construct(doc, hints)
                self.assertLessEqual(out["lower_squared"], true)
                self.assertLessEqual(true, out["upper_squared"])
                if hints == precise:
                    self.assertTrue(claim["exact"])
                    self.assertEqual(out["upper_squared"], true)

    def test_horizontal_limit_and_vertical(self):
        data = {"k": 2, "types": [[0, 0, 2], [0, 3, 1], [0, 18, 4]]}
        claim, out = construct(data, [-3, 9, -8])
        self.assertTrue(claim["exact"])
        self.assertEqual(out["upper_squared"], 1)
        data = {"k": 2, "types": [["1/2", "3/4", 1], ["-1/2", "3/4", 1]]}
        self.assertEqual(construct(data, [3, -3])[1]["lower_squared"], 3)
        data["types"][0][1] = "749/1000"
        with self.assertRaisesRegex(ValueError, "harmonic"):
            construct(data, [3, -3])

    def test_unequal_caps(self):
        data = {"k": 2, "types": [["1/8", 1, 3], ["-1/4", 1, 4]]}
        claim, out = construct(data, [1, -1])
        self.assertEqual(sum(claim["take"]), 3)
        self.assertTrue(out["exact"])

    def test_heat_coefficients(self):
        doc = bench.temperature(7)
        cert, _ = construct(doc, label(rows(doc), "13/12"))
        row = bench.analyze(7, doc, cert)
        self.assertEqual(row["direct_trials"], 86589)
        self.assertEqual(row["complement_classes"], 1716)
        for t in (Q(-1), Q(-3,7), Q(0), Q(5,11), Q(1)):
            y = 1-t*t
            right = prod(1-y+y*y/(4*b) for _, b, _ in rows(doc)[::2])
            left = prod((((t-a)**2+b)/((1-a)**2+b))**k for a,b,k in rows(doc))
            self.assertEqual(left, right)

    def test_forged_optimum(self):
        doc = bench.temperature(7)
        coarse, stats = construct(doc, [0]*14)
        self.assertFalse(coarse["exact"])
        self.assertLess(stats["lower_squared"], stats["upper_squared"])
        with self.assertRaisesRegex(ValueError, "exact"):
            verify(doc, dict(coarse, exact=True))
        for k, value in (("take", [0]*14), ("take", [True]*7+[0]*7), ("scores", [0,1]),
                         ("input", "abc"), ("format", None), ("scores", [1.0]*14)):
            with self.assertRaises(ValueError):
                verify(doc, dict(coarse, **{k:value}))
        with self.assertRaisesRegex(ValueError, "state"):
            verify(doc, coarse, 1)
        self.assertEqual(coarse["input"], ident(doc))

    def test_resume_monotone(self):
        doc = bench.temperature(7)
        with TemporaryDirectory() as tmp:
            p = Path(tmp)/"certificate.json"
            a = write_checked(doc, p, [], explicit=[0]*14)
            old = p.read_bytes()
            with self.assertRaises(ValueError):
                write_checked(doc, p, ["13/12"])
            with self.assertRaisesRegex(ValueError, "wrong instance"):
                write_checked(bench.temperature(15), p, ["13/12"], resume=True)
            self.assertEqual(old, p.read_bytes())
            b = write_checked(doc, p, ["13/12"], resume=True)
            self.assertLessEqual(a["lower_squared"], b["lower_squared"])
            self.assertGreaterEqual(a["upper_squared"], b["upper_squared"])
            self.assertTrue(b["exact"])
            self.assertEqual(b, verify(doc, read(p)))
            old = p.read_bytes()
            self.assertEqual(b, write_checked(doc, p, ["11/10"], resume=True))
            self.assertEqual(old, p.read_bytes())

    def test_malformed(self):
        for val in (None, True, -1, 0, "1"):
            with self.assertRaises(ValueError):
                rows({"k":2, "types":[[0,0,val],[0,2,4]]})
        with self.assertRaises(ValueError):
            rows({"k":2, "types":[[1,7,2],[1,"7",2]]})
        with self.assertRaises(ValueError):
            label(rows(bench.temperature(7)), "1")
        with TemporaryDirectory() as tmp:
            p = Path(tmp)/"input.json"
            p.write_text('{"k":2,"k":2}', encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "duplicate"):
                read(p)

    def test_null_scores_cannot_overwrite(self):
        with TemporaryDirectory() as tmp:
            p = Path(tmp)
            doc = bench.temperature(7)
            source, score, out = p/"input.json", p/"score.json", p/"result.json"
            source.write_text(json.dumps(doc), encoding="utf-8")
            score.write_text("null", encoding="utf-8")
            cmd = [sys.executable, "-BSO", str(Path(__file__).with_name("ratio_split.py")),
                   str(source), str(out), "--scores", str(score)]
            failed = run(cmd, capture_output=True, text=True)
            self.assertEqual(failed.returncode, 2)
            self.assertIn("JSON array", failed.stderr)
            self.assertFalse(out.exists())
            write_checked(doc, out, [], explicit=[0]*14)
            saved = out.read_bytes()
            self.assertEqual(run(cmd+["--resume"], capture_output=True).returncode, 2)
            self.assertEqual(saved, out.read_bytes())
