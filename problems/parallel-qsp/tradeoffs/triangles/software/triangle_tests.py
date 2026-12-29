"""Portable regression tests for count triangle certificates and checkpoints.

With Python 3.12, run python3 -BSO triangle_tests.py alongside the software.
Only the standard library and the solver, reader and their dependencies are needed.
"""

import json
import os
import subprocess
import sys
import unittest
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import prod
from pathlib import Path
from tempfile import NamedTemporaryFile
from unittest.mock import patch

import counts_data
import triangle as solver
import triangle_check as reader


def narrow(delta):
    return {"k": 2, "q": 2, "sites": [["-" + delta, 1], [0, 2], [delta, 1]]}


def multistep():
    return {"k": 4, "q": 5, "sites": [[-1, 3], [0, 6], [1, 11]]}


def canonical(record):
    return counts_data.decode(counts_data.dump(record).encode("utf-8"))


def rows_of(report):
    """Expand the small reports only."""
    return tuple(
        sorted(tuple(item["counts"]) for item in report["rows"] for _ in range(item["times"]))
    )


def endpoint_norm(row):
    """Exact norm of (x+1)^a (x-1)^b on the signal interval."""
    a, b = row
    return Q((2 * a) ** a * (2 * b) ** b, (a + b) ** (a + b))


def all_costs(k, q, u, v, radius):
    """Enumerate small degree-capped tables directly, including empty slots."""
    choices = [
        (x, y)
        for x in range(q + 1)
        for y in range(q - x + 1)
        if abs(k * x - u) <= k * radius and abs(k * y - v) <= k * radius
    ]
    return {
        rows: prod(map(endpoint_norm, rows)) / endpoint_norm((u, v))
        for rows in combinations_with_replacement(choices, k)
        if tuple(map(sum, zip(*rows, strict=True))) == (u, v)
    }


class CertificateTests(unittest.TestCase):
    def check_result(self, p, bits=8, *, exact=True):
        doc = canonical(solver.solve(p, bits))
        answer = reader.verify(p, doc, bits=bits, exact=exact)
        self.assertTrue(answer["complete"])
        self.assertEqual(answer["exact_choice"], answer["criterion"] != "interval")
        self.assertLessEqual(answer["row_norms"], 6)
        self.assertLessEqual(len(answer["checks"]), 3)
        self.assertEqual(sum(r["times"] for r in answer["rows"]), p["k"])
        sites = p["sites"] if "sites" in p else p["quadratics"]
        for i, item in enumerate(sites):
            self.assertEqual(sum(r["times"] * r["counts"][i] for r in answer["rows"]), item[-1])
        lower, upper = answer["log_K"]["minimum"]
        a, b = answer["log_K"]["chosen"]
        self.assertTrue(0 <= lower <= a <= b == upper)
        power = answer["log_K"]["denominator_power"]
        self.assertLessEqual((upper - lower) << bits, 1 << power)
        return doc, answer

    def test_resolved_reverse_exchange(self):
        # At eight bits the raw log intervals already prove that the
        # separated zero roots should be paired together.
        p = narrow("1e-5")
        _, r = self.check_result(p)
        self.assertEqual(rows_of(r), ((0, 2, 0), (1, 0, 1)))
        self.assertEqual(r["criterion"], "unit")
        self.assertEqual(r["log_K"]["chosen"], [0, 0])

    def test_interval_is_not_exact(self):
        # Pairing one zero with each outer root costs (1+d)/(1-d)>1.
        # Pairing the zeros with each other gives K=1.
        p = narrow("1e-20")
        doc, r = self.check_result(p, 48, exact=False)
        self.assertEqual(rows_of(r), ((0, 1, 1), (1, 1, 0)))
        self.assertEqual(r["criterion"], "interval")
        self.assertEqual(r["log_K"]["minimum"][0], 0)
        self.assertGreater(r["log_K"]["chosen"][1], 0)
        self.assertLessEqual(max(c["upper_defect"] for c in r["checks"]), 8)
        with self.assertRaises(ValueError):
            reader.verify(p, doc, exact=True)
        with self.assertRaises(ValueError):
            reader.verify(p, doc, bits=49)
        _, fine = self.check_result(p, 96)
        self.assertEqual(fine["criterion"], "unit")
        self.assertEqual(rows_of(fine), ((0, 2, 0), (1, 0, 1)))

    def test_defect_boundary(self):
        # An externally supplied feasible triangle can use the eight-unit
        # allowance. A larger defect needs a separate supporting proof.
        def trial(left, right):
            p = {"k": 2, "q": 2, "sites": [[left, 1], [right, 1], [0, 2]]}
            return p, {
                "input": p,
                "bits": 8,
                "format": reader.FORMAT,
                "vertices": [[0, 1], [1, 0], [0, 0]],
            }

        p, doc = trial("-11e-6", "12e-6")
        report = reader.verify(p, doc)
        self.assertEqual(report["criterion"], "interval")
        self.assertEqual(report["checks"][0]["upper_defect"], 8)
        self.assertFalse(report["checks"][0]["lifted"])
        self.assertEqual(report["log_K"]["minimum"][0], 0)
        with self.assertRaises(ValueError):
            reader.verify(p, doc, exact=True)
        p, doc = trial("-11e-6", "11e-6")
        with self.assertRaisesRegex(ValueError, "flip inequalities"):
            reader.verify(p, doc)

        # The coordinate order changes the regularizer. Here its support
        # separately justifies an interval for a nine-unit defect.
        p = narrow("11e-6")
        doc = dict(doc, input=p, vertices=[[0, 1], [1, 1], [0, 2]])
        report = reader.verify(p, doc)
        self.assertEqual(report["criterion"], "interval")
        self.assertEqual(report["checks"][0]["upper_defect"], 9)
        self.assertTrue(report["checks"][0]["lifted"])
        with self.assertRaises(ValueError):
            reader.verify(p, doc, exact=True)

    def test_inactive_endpoint_and_equal_products(self):
        # The first factor x^2-1/4 attains both endpoint maxima.
        # The site -1 is absent in this factor and present in the other.
        p = {"k": 4, "q": 2, "sites": [[-1, 1], ["-1/2", 4], ["1/2", 3]], "radius": 1}
        for bits in (8, 48, 96):
            _, r = self.check_result(p, bits)
            self.assertEqual(r["criterion"], "unit")
            self.assertEqual(rows_of(r), ((0, 1, 1),) * 3 + ((1, 1, 0),))
        p = {"k": 2, "q": 3, "quadratics": [["-1/3", 3], ["1/3", 1], ["2/3", "7/9", 2]]}
        _, r = self.check_result(p)
        self.assertEqual(r["criterion"], "exact")
        self.assertIn("equal products", [c["exact"] for c in r["checks"]])
        # These large exponents must be handled by cancellation.
        t = 10**200
        self.assertTrue(reader.equal_product({6: t, 35: t, 14: -t, 15: -t}))
        self.assertFalse(reader.equal_product({6: t, 35: t, 14: -t, 15: 1 - t}))

    def test_partial_tie_evidence(self):
        # Exactly one of two neighbors is settled by a common maximizing
        # point. The second comparison must keep the report approximate.
        p = {"k": 3, "q": 3, "sites": [["-1e-20", 2], ["1e-20", 4]]}
        doc = {
            "format": reader.FORMAT,
            "input": p,
            "bits": 8,
            "vertices": [[0, 1], [1, 1], [1, 2]],
        }
        report = reader.verify(p, doc)
        self.assertEqual(report["criterion"], "interval")
        self.assertEqual({item["exact"] for item in report["checks"]}, {"common peak", None})
        with self.assertRaises(ValueError):
            reader.verify(p, doc, exact=True)

    def test_slack_and_radius(self):
        empty = 0
        for k, q in [(2, 2), (3, 2), (3, 3), (4, 2)]:
            for n in range(2, k * q + 1):
                for u in range(1, n):
                    v = n - u
                    for radius in (Q(q), Q(2, 3)):
                        p = {"k": k, "q": q, "sites": [[-1, u], [1, v]], "radius": str(radius)}
                        with self.subTest(problem=p):
                            costs = all_costs(k, q, u, v, radius)
                            if not costs:
                                with self.assertRaises(ValueError):
                                    solver.solve(p, 8)
                                continue
                            _, report = self.check_result(p)
                            chosen = rows_of(report)
                            self.assertEqual(costs[chosen], min(costs.values()))
                            empty += int((0, 0) in chosen)
        self.assertGreater(empty, 0)
        _, r = self.check_result({"k": 5, "q": 3, "sites": [[0, 2]]})
        self.assertEqual(r["criterion"], "unit")
        self.assertEqual(rows_of(r), ((0,),) * 3 + ((1,),) * 2)

    def test_boundaries_and_input_errors(self):
        p = {"k": 3, "q": 2, "sites": [[-1, 2], [1, 4]], "radius": "2/3"}
        doc, r = self.check_result(p)
        self.assertEqual(r["criterion"], "edge")
        with self.assertRaises(ValueError):
            reader.verify(p, dict(doc, vertices=list(reversed(doc["vertices"]))))
        for change in [
            {"radius": "0.6666666666666666"},
            {"radius": "-1/5"},
            {"radius": True},
            {"radius": "1/0"},
            {"radius": "1e4097"},
            {"k": True},
            {"q": 0},
            {"sites": [[0, 3], [1, 5]]},
            {"sites": [[0, 1], [1, 2], [2, 1]]},
            {"sites": [[0, 1], [1, 2], [2, 1], [3, 2]]},
            {"sites": [[0, 1, 2], [0, -1, 4]]},
            {"sites": [[0, True]]},
            {"sites": []},
            {"degrees": [2, 2, 2]},
        ]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                solver.solve(p | change, 8)
        with self.assertRaises(ValueError):
            solver.solve({"k": 3, "q": 2, "quadratics": [[0, "-1/5", 6]]})
        for raw in [b'{"q":1,"q":2}', b"[0.5]", b"[1e-2]", b"[NaN]", b"[Infinity]"]:
            with self.assertRaises(ValueError):
                counts_data.decode(raw)
        for bits in [7, True, 4097]:
            with self.assertRaises(ValueError):
                solver.solve(p, bits)
        for limit in [-1, True, "0"]:
            with self.assertRaises(ValueError):
                solver.solve(p, 8, steps=limit)
        self.check_result({"k": 2, "q": 1, "sites": [[-1, 1], [1, 1]]}, 4096)

    def test_reader_rejects_invalid_proofs(self):
        p = multistep()
        good, r = self.check_result(p, 16)
        self.assertEqual(len(good["vertices"]), 3)
        self.assertEqual(len(r["rows"]), 2)  # Retain the zero-weight certificate vertex.
        for bad in [
            {"format": solver.SEED_FORMAT},
            {"input": p | {"radius": 5}},
            {"bits": False},
            {"exact_choice": True},
            {"vertices": good["vertices"][:2]},
            {"vertices": [[0, 0], [1, 1], [1, 1]]},
            {"vertices": [[0, 0], [2, 0], [0, 2]]},
            {"vertices": [[0, 0], [1, 0], [0, 1]]},
            {"vertices": [[0, 0], [True, 1], [1, 2]]},
            {"vertices": [[-1, 0], [0, 0], [0, 1]]},
        ]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                reader.verify(p, good | bad)
        # A feasible starting triangle can have a provably bad exchange.
        seed = solver.solve(p, 16, steps=0)
        with self.assertRaisesRegex(ValueError, "flip inequalities"):
            reader.verify(p, seed | {"format": reader.FORMAT})
        with self.assertRaises(ValueError):
            reader.verify(p, good, bits=True)

    def test_binary_multiplicities(self):
        q = 10**128
        k = q + 1
        n = k * q
        p = {
            "k": k,
            "q": q,
            "sites": [[-1, n // 3 + 1], [1, n // 3 + 1], [0, n - 2 * (n // 3) - 2]],
        }
        doc, r = self.check_result(p, 24)
        self.assertLess(len(counts_data.dump(doc)), 6000)
        self.assertTrue(all(sum(row["counts"]) == q for row in r["rows"]))
        self.check_result(
            {"k": k, "q": q, "sites": [[-1, n // 3 + 1], [1, n // 3 + 2]], "radius": 1}, 24
        )


class WalkTests(unittest.TestCase):
    def test_obtuse_seed_and_statistics(self):
        p = {"k": 3, "q": 3, "sites": [[-1, 3], [1, 4], [0, 2]]}
        seed = {
            "format": solver.SEED_FORMAT,
            "bits": 8,
            "input": p,
            "vertices": [[1, 1], [2, 1], [0, 2]],
        }
        self.assertFalse(solver.validate(p, seed, 8)["complete"])
        stats = {}
        result = solver.solve(p, 8, previous=seed, stats=stats)
        self.assertGreater(stats["phases"], 0)
        r = reader.verify(p, result, exact=True)
        fresh = reader.verify(p, solver.solve(p, 8), exact=True)
        self.assertEqual(rows_of(r), rows_of(fresh))
        self.assertEqual(solver.solve(p, 8, previous=result, stats=stats), result)
        self.assertEqual(stats, {"phases": 0, "comparisons": 0, "search_rows": 0})
        for bad in [
            seed | {"bits": 9},
            seed | {"vertices": [[0, 0], [1, 0], [0, 1]]},
            seed | {"vertices": [[0, 0], [1, 1], [0, 2]]},
            seed | {"input": p | {"radius": 3}},
        ]:
            with self.assertRaises(ValueError):
                solver.solve(p, 8, previous=bad)

    def test_resume_every_phase(self):
        p = multistep()
        expected = solver.solve(p, 16)
        state = solver.solve(p, 16, steps=0)
        self.assertEqual(state["format"], solver.SEED_FORMAT)
        with self.assertRaises(ValueError):
            reader.verify(p, state)
        for _ in range(3 * p["q"].bit_length() + 8):
            if state["format"] == reader.FORMAT:
                break
            self.assertEqual(solver.solve(p, 16, previous=state, steps=0), state)
            state = canonical(solver.solve(p, 16, previous=state, steps=1))
        self.assertEqual(state, expected)
        reader.verify(p, state, exact=True)

    def test_nonmonotone_certified_answers(self):
        # The exact cost is convex. Deliberate uncertainty hides a strict
        # decrease at piece 5 even though piece 6 still certifies a decrease.
        m = reader.Problem({"k": 4, "q": 40, "sites": [[-1, 41], [0, 41], [1, 78]]}, 8)
        goal, total = solver.target(m)

        def bounds(p):
            x, y = p
            z = y - 9 * x
            value = z * (z - 1) // 2
            return value - 2 * (p == (11, 13)), value + 2 * (p == (10, 8))

        def improves(a, b, c, d):
            return bounds(a)[0] + bounds(b)[0] > bounds(c)[1] + bounds(d)[1]

        y, x, z = (10, 10), (11, 10), (10, 11)
        _, d, b = reader.weights([y, x, z], goal, total)

        def trial(r):
            i = (b + (total - d) * r) // total
            j = i - r
            return improves((11, 10 + i), (10, 11 + j), (10, 10 + j), (11, 11 + i))

        self.assertEqual([trial(i) for i in range(7)], [True] * 5 + [False, True])
        result = solver.strip(m, goal, total, improves, y, x, z)
        self.assertEqual(result, [(11, 15), (10, 8), (10, 9)])
        self.assertGreater(min(reader.weights(result, goal, total)), 0)
        for a, b, c, d in reader.flips(result):
            if m.inside(d):
                self.assertFalse(improves(a, b, c, d))

    def test_large_jump(self):
        q = 10**32
        m = reader.Problem(
            {"k": 4, "q": q, "sites": [[-1, q + 1], [0, q + 1], [1, 2 * q - 2]]}, 8
        )
        calls = 0

        def price(p):
            return (p[0] + (q // 8) * p[1]) ** 2

        def improves(a, b, c, d):
            nonlocal calls
            calls += 1
            self.assertLess(calls, 12 * q.bit_length() + 20)
            return price(a) + price(b) > price(c) + price(d)

        pts = solver.search(m, improves)
        self.assertGreater(max(abs(a[0] - b[0]) for a in pts for b in pts), q // 10)
        for a, b, c, d in reader.flips(pts):
            if m.inside(d):
                self.assertFalse(improves(a, b, c, d))


class CommandTests(unittest.TestCase):
    def setUp(self):
        with NamedTemporaryFile(prefix="triangle-test-", suffix=".json", delete=False) as f:
            self.source = Path(f.name)
        self.addCleanup(self.source.unlink, missing_ok=True)
        self.proof = self.source.with_suffix(".proof.json")
        self.assertFalse(os.path.lexists(self.proof))
        self.addCleanup(self.proof.unlink, missing_ok=True)
        self.problem = multistep()
        self.write(self.source, self.problem)

    @staticmethod
    def write(path, obj):
        path.write_text(counts_data.dump(obj), encoding="utf-8")

    def command(self, tool, *args, cap=None, ok=True, wide=False):
        cmd = [sys.executable, "-BSO"]
        if cap is not None:
            cmd += ["-X", f"int_max_str_digits={cap}"]
        env = os.environ.copy()
        env.pop("PYTHONINTMAXSTRDIGITS", None)
        p = subprocess.run(
            [*cmd, Path(tool.__file__).resolve(), self.source, self.proof, *args],
            check=False,
            capture_output=True,
            text=True,
            env=env,
            timeout=120,
        )
        if ok:
            self.assertEqual(p.returncode, 0, p.stderr)
            return json.loads(p.stdout, parse_int=str) if wide else json.loads(p.stdout)
        self.assertNotEqual(p.returncode, 0, p.stdout)
        self.assertNotIn("Traceback", p.stderr)
        self.assertEqual(p.stdout, "")
        return p.stderr

    def test_cli_resume_and_precision(self):
        report = self.command(solver, "--bits", "16", "--steps", "0")
        self.assertFalse(report["complete"])
        saved = self.proof.read_bytes()
        self.command(reader, ok=False)
        self.command(solver, "--bits", "16", ok=False)
        self.command(solver, "--bits", "17", "--resume", ok=False)
        self.write(self.source, self.problem | {"radius": 5})
        self.command(solver, "--bits", "16", "--resume", ok=False)
        self.assertEqual(self.proof.read_bytes(), saved)
        self.write(self.source, self.problem)
        result = self.command(solver, "--bits", "16", "--resume")
        self.assertEqual(result, self.command(reader, "--exact", "--bits", "16"))
        self.command(reader, "--bits", "17", ok=False)
        inode = self.proof.stat().st_ino
        self.assertEqual(self.command(solver, "--bits", "16", "--resume"), result)
        self.assertEqual(self.proof.stat().st_ino, inode)

    def test_null_and_malformed_state(self):
        for bad in [b"null", b"{}", b'{"bits":8,"bits":48}']:
            self.proof.write_bytes(bad)
            self.command(solver, "--resume", ok=False)
            self.assertEqual(self.proof.read_bytes(), bad)
        self.write(self.source, narrow("1e-20"))
        self.write(self.proof, solver.solve(narrow("1e-20"), 48))
        self.assertFalse(self.command(reader)["exact_choice"])
        self.command(reader, "--exact", ok=False)

    def test_alias_rejection(self):
        before = self.source.read_bytes()
        with patch.object(self, "proof", self.source):
            self.command(solver, "--resume", ok=False)
        self.assertEqual(self.source.read_bytes(), before)
        try:
            os.link(self.source, self.proof)
        except OSError as error:
            self.skipTest(f"Hard links unavailable: {error}")
        self.command(solver, "--resume", ok=False)
        self.assertTrue(self.source.samefile(self.proof))
        self.proof.unlink()
        try:
            self.proof.symlink_to(self.source)
        except OSError as error:
            self.skipTest(f"Symbolic links unavailable: {error}")
        self.command(solver, "--resume", ok=False)
        self.assertTrue(self.proof.is_symlink())
        self.assertEqual(self.source.read_bytes(), before)

    def test_guarded_replacement(self):
        seed = solver.solve(self.problem, 16, steps=0)
        proof = solver.solve(self.problem, 16)
        journal = solver.Journal(self.proof, self.problem, False, self.source, 16)
        journal.save(seed)
        before = self.proof.read_bytes()
        with self.assertRaises(ValueError):
            journal.save(proof | {"bits": 8})
        with (
            patch.object(solver.os, "fsync", side_effect=OSError("interrupted")),
            self.assertRaises(OSError),
        ):
            journal.save(proof)
        self.assertEqual(self.proof.read_bytes(), before)
        self.write(self.source, self.problem | {"radius": 5})
        with self.assertRaises(ValueError):
            journal.save(seed)
        self.write(self.source, self.problem)
        self.proof.write_bytes(b"null")
        with self.assertRaises(ValueError):
            journal.save(seed)
        self.assertEqual(self.proof.read_bytes(), b"null")
        self.proof.write_bytes(before)
        replace = os.replace

        def interrupted(tmp, dst):
            replace(tmp, dst)
            raise OSError("interruption after replacement")

        with patch.object(solver.os, "replace", interrupted), self.assertRaises(OSError):
            journal.save(proof)
        resumed = self.command(solver, "--bits", "16", "--resume")
        self.assertEqual(resumed, reader.verify(self.problem, proof))

    def test_wide_report(self):
        # The input fits 640 digits. The full log numerator needs more.
        n = 10**220
        p = {"k": 2, "q": n, "sites": [[-1, 2 * n]]}
        self.write(self.source, p)
        error = self.command(solver, "--bits", "8", cap=640, ok=False)
        self.assertIn("larger finite", error)
        self.assertFalse(self.proof.exists())
        result = self.command(solver, "--bits", "8", cap=1000)
        self.assertTrue(result["exact_choice"])
        saved = self.proof.read_bytes()
        self.assertIn("larger finite", self.command(reader, cap=640, ok=False))
        self.assertEqual(self.proof.read_bytes(), saved)
        self.assertEqual(self.command(reader, "--exact", cap=1000), result)

    def test_cli_widens_default(self):
        # Construct text without changing the test runner's integer limit.
        count = "1" + "0" * 4400
        self.source.write_text(
            '{"k":' + count + ',"q":1,"sites":[[0,' + count + "]]}", encoding="ascii"
        )
        self.command(solver, "--bits", "8", cap=4300, ok=False)
        self.assertFalse(self.proof.exists())
        result = self.command(solver, "--bits", "8", wide=True)
        self.assertEqual(result["rows"][0]["times"], count)
        self.assertEqual(self.command(reader, "--exact", wide=True), result)

    def test_wide_report_preserves_checkpoint(self):
        n = 10**220
        p = {"k": 3, "q": n, "sites": [[1, 1], [2, 1], [3, 3 * n - 2]]}
        self.write(self.source, p)
        opts = ("--bits", "8", "--resume")
        self.assertFalse(self.command(solver, *opts, "--steps", "0", cap=640)["complete"])
        saved = self.proof.read_bytes()
        self.assertIn("larger finite", self.command(solver, *opts, cap=640, ok=False))
        self.assertEqual(self.proof.read_bytes(), saved)
        self.assertEqual(self.command(solver, *opts, cap=1000)["criterion"], "unit")


if __name__ == "__main__":
    unittest.main()
