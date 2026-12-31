"""Whole-certificate, mutation and small exhaustive checks of the lift method."""
import json
from copy import deepcopy
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from unittest import TestCase, main, skipUnless
from unittest.mock import patch
import os

from lift_check import adverse, limits, norm, parse, read, sector, verify
from lift_bench import heat, heat_cost
from lift_split import Run, bounds, enclose, evaluate, geometry, minimize, run, save


class LiftTests(TestCase):
    def test_finite_greedy(self):
        gen = Random(2097)
        tested = 0
        for ntypes in range(1, 6):
            for _ in range(55):
                z = tuple((F(i-gen.randrange(3), 3), F(1+i, gen.randrange(1, 10)),
                           gen.randrange(1, 4)) for i in range(ntypes))
                k = sum(t[2] for t in z)//2
                g = {i for i in range(ntypes) if gen.randrange(2)}
                limit = gen.randrange(-1, k+1)
                box = tuple(tuple(sorted((gen.randint(0, m), gen.randint(0, m))))
                            for _, _, m in z)
                rows = [v for v in product(*(range(a, b+1) for a, b in box))
                        if sum(v) == k and sum(v[i] for i in g) <= limit]
                self.assertEqual(bool(rows), limits(box, k, g, limit))
                s, t = F(gen.randrange(-6, 7), 7), F(gen.randrange(-6, 7), 7)
                selected = minimize(z, box, g, limit, s, t)
                if not rows:
                    self.assertIsNone(selected)
                    continue
                tested += 1
                self.assertIn(selected, rows)
                low = min(bounds(z, row, s, t) for row in rows)
                self.assertEqual(low, bounds(z, selected, s, t))
                self.assertEqual(low, adverse(z, [u[2] for u in z], k, g, limit, box, s, t))
        self.assertGreater(tested, 30)

    def test_lifted_norm(self):
        for spec in ([[0, 0, 8], [1, 0, 1], [-1, 0, 1]],
                     [["3/4", "1/64", 3], ["-7/8", "1/100", 3]],
                     [[1, 0, 1], [-1, 0, 1]]):
            z = parse({"k": 2, "types": spec})
            m = tuple(t[2] for t in z)
            cert, lo, hi = enclose(z, m, 18)
            self.assertEqual((lo, hi), norm(z, m, cert))
            self.assertLessEqual(max(evaluate(z, m, F(j, 64)) for j in range(-64, 65)), hi)
            self.assertLessEqual(hi, lo*(1+F(1, 2**18)))
            if spec[0][2] == 8:
                # R(x)=(x^2)^8 (1-x^2)^2 has its nonzero maximum at x^2=4/5.
                self.assertLessEqual(lo, F(4, 5)**8/25)
                self.assertGreaterEqual(hi, F(4, 5)**8/25)
            for damaged in ("E", "", cert[2][1:], cert[2]+"L"):
                with self.assertRaises(ValueError):
                    norm(z, m, [*cert[:2], damaged])

    def test_exact_small_splits(self):
        for n in (7, 8, 9):
            types = [[str(F(2*i-n, 6*n)), str(F(i*i+1, n*n+1)), 1] for i in range(n)]
            d = {"k": 2, "types": types}
            z = parse(d)
            s = Run(d)
            def brute(row):
                return max(bounds(z, row, F(x), F(y)) for x in [-1, 1] for y in [-1, 1])
            best = min(brute(row) for row in product([0, 1], repeat=n) if sum(row) == n//2)
            full = max(evaluate(z, [1]*n, F(x)) for x in [-1, 1])
            for _ in range(3):
                summary = verify(d, s.claim)
                self.assertLessEqual(summary["lo"], best/full)
                self.assertGreaterEqual(summary["hi"], best/full)
                if summary["optimal"]:
                    self.assertEqual(summary["hi"], best/full)
                    break
                if not s.step():
                    break

    def test_pairing(self):
        for f in (1, 28):
            d = heat(7, f)
            c = Run(d, F(3, 5)).claim
            summary = heat_cost(d, c, "", f)
            self.assertLess(summary["trial_rule"], summary["cyclic_rule"])
            self.assertGreater(summary["trial_rule"], summary["mixture_rule"])
            self.assertTrue(verify(d, c, True)["optimal"])

    def test_geometry(self):
        x = F(1, 2)
        for data, expected in (
             ([[0, 0, 5], [1, "1/64", 1]], "pass"),
             ([[0, 4, 3]], "fail"),
             ([[0, 0, 60], ["9/10", "1/16", 1]], "fail"),
             ([[-2, "1/16", 1], [2, "1/9", 1]], "pass"),
             ([[0, 0, 9], ["2/3", "1/400", 1], ["-3/2", "1/32", 1]], "pass")):
            z = parse({"k": 2, "types": data})
            whole = enclose(z, tuple(t[2] for t in z), bits=16)
            proof = geometry(z, x, whole)
            self.assertEqual(expected, sector(z, proof, whole[1:]))
            with self.assertRaises(ValueError):
                sector(z, {"theta": "0", "tests": proof["tests"]}, whole[1:])
        self.assertEqual("unknown", sector(z, {"theta": "1/2", "tests": ["?"]*3}, whole[1:]))

    def test_damage(self):
        d = heat(7, 1)
        proof = Run(d, F(3, 5)).claim
        for path, bad in ((("row", 0), True), (("row", 0), 2), (("input",), "none"),
                          (("cover", "group"), [1, 1]), (("cover", "cut"), 10),
                          (("cover", "trees", 0), "empty"), (("cover", "trees", 1), ["2", "0"]),
                          (("cover", "trees", 1), [0, 1, [], []]),
                          (("peaks", 0, 0), "0"), (("geometry", "theta"), "1/100"),
                          (("peaks", 2, 2), "S"), (("rounds",), 1)):
            c = deepcopy(proof)
            obj = c
            for key in path[:-1]:
                obj = obj[key]
            obj[path[-1]] = bad
            with self.assertRaises(ValueError):
                verify(d, c)
        c = deepcopy(proof)
        c["cover"]["trees"][1] = []
        self.assertEqual(verify(d, c)["lo"], 1)
        with self.assertRaises(ValueError):
            verify(d, c, True)

    def test_resume(self):
        d = {"k": 2, "types": [[0, 0, 2], [1, "1/100", 2], [-1, "1/100", 1]]}
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"spec"
            out = Path(tmp)/"proof"
            path.write_text(json.dumps(d))
            report = run(path, out, bits=16)
            self.assertFalse(report["optimal"])
            prior = out.read_bytes()
            self.assertEqual(report, run(path, out, bits=16, resume=True))
            self.assertEqual(prior, out.read_bytes())
            with self.assertRaises(ValueError):
                run(path, out, bits=17, steps=1, resume=True)
            self.assertEqual(prior, out.read_bytes())
            record = run(path, out, bits=16, steps=2, resume=True)
            self.assertEqual(read(out)["rounds"], 2)
            self.assertGreaterEqual(record["lo"], report["lo"])
            self.assertLessEqual(record["hi"], report["hi"])
            self.assertEqual(record, verify(d, read(out)))
            path.write_text(json.dumps(heat(7, 1)))
            with self.assertRaises(ValueError):
                run(path, out, bits=16, steps=2, resume=True)
            out.write_text('{"fields":1,"fields":2}')
            with self.assertRaises(ValueError):
                read(out)

    def test_renewed_probe(self):
        d = {"k": 2, "types": [["-2", "1/8", 3], ["-3/4", "1/8", 1],
                                  ["1/2", "1/32", 1], ["5/8", "1/8", 1],
                                  ["1", "1/32", 2]]}
        with TemporaryDirectory() as tmp:
            src, target = Path(tmp)/"p", Path(tmp)/"q"
            src.write_text(json.dumps(d))
            a = run(src, target, F(9, 10), 8, 1)
            self.assertEqual(a["lo"], F(4338776497, 3810557952))
            b = run(src, target, F(9, 10), 8, 1, True)
            self.assertGreaterEqual(b["lo"], a["lo"])
            self.assertLessEqual(b["hi"], a["hi"])
            self.assertEqual(b, verify(d, read(target)))

    def test_refresh_before_stop(self):
        d = heat(7, 28)
        proof = Run(d, F(3, 5)).claim
        proof["cover"]["trees"][1] = []
        self.assertFalse(verify(d, proof)["optimal"])
        with TemporaryDirectory() as tmp:
            src, target = Path(tmp)/"p", Path(tmp)/"q"
            src.write_text(json.dumps(d))
            target.write_text(json.dumps(proof))
            updated = run(src, target, F(3, 5), 32, 3, True)
            self.assertTrue(updated["optimal"])
            self.assertEqual(updated, verify(d, read(target), True, True))

    def test_fixture_binding(self):
        d = heat(7, 28)
        proof = Run(d, F(3, 5)).claim
        for bad in (True, 1.0):
            alt = deepcopy(d)
            alt["types"][0][2] = bad
            with self.assertRaises(ValueError):
                heat_cost(alt, proof, "mutated", 28)
        proof["geometry"]["theta"] = "99/100"
        with self.assertRaises(ValueError):
            heat_cost(d, proof, "mutated", 28)

    def test_window(self):
        # x^8 (1-x^2)^2. Only four ordered count rows survive.
        d = {"k": 2, "types": [[0, 0, 4], [-1, 0, 1], [1, 0, 1]]}
        s = Run(d, bits=16)
        for _ in range(25):
            if not s.step():
                break
        out = verify(d, s.claim, exact=True)
        self.assertIn(s.claim["row"], [[1, 1, 1], [3, 0, 0]])
        self.assertLessEqual(out["lo"], F(27, 4))
        self.assertGreaterEqual(out["hi"], F(27, 4))
        self.assertLess(out["gap"], F(10001, 10000))
        # A nonwinning row cannot use an incumbent exemption.
        forged = deepcopy(s.claim)
        forged["row"] = [2, 0, 1]
        z = parse(d)
        forged["peaks"][1:] = [enclose(z, row, 16)[0] for row in ([2, 0, 1], [2, 1, 0])]
        self.assertFalse(verify(d, forged)["optimal"])
        with self.assertRaises(ValueError):
            verify(d, forged, exact=True)

    @skipUnless(os.name == "posix", "directory locking is POSIX only")
    def test_serialized_replace(self):
        import fcntl
        d = {"k": 2, "types": [[0, 0, 4], [-1, 0, 1], [1, 0, 1]]}
        state = Run(d, bits=12)
        with TemporaryDirectory() as tmp:
            out = Path(tmp)/"proof"
            earlier, snapshot = save(d, out, state.claim, None)
            self.assertTrue(state.step())
            stale = deepcopy(state.claim)
            while state.step():
                pass
            replace = os.replace
            def during_replace(src, dst):
                fd = os.open(tmp, os.O_RDONLY | os.O_DIRECTORY)
                try:
                    with self.assertRaises(BlockingIOError):
                        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                finally:
                    os.close(fd)
                replace(src, dst)
            with patch("lift_split.os.replace", side_effect=during_replace) as move:
                report, current = save(d, out, state.claim, snapshot, earlier)
                self.assertTrue(move.called)
            self.assertTrue(report["optimal"])
            with self.assertRaisesRegex(ValueError, "checkpoint changed"):
                save(d, out, stale, snapshot, earlier)
            self.assertEqual(current, out.read_bytes())
            self.assertEqual(report, verify(d, read(out), True))


if __name__ == "__main__":
    main()
