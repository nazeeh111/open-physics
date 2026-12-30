"""Check imports, proof round trips, data integrity and exactness flags."""

import json
import os
import subprocess
import sys
import unittest
from collections import Counter
from contextlib import contextmanager
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from tempfile import NamedTemporaryFile
from unittest.mock import patch

import price_check as read
import price_solve as solve
from study_files import write_once


def small():
    return {"k": 2, "q": 3, "sites": [[-1, 3], [1, 3]]}


def mixed_frontier(mixed):
    tree = ["line", [2, 1], [-1, 1]]
    if mixed:
        tree = ["cut", [0, 1], 1, tree, ["pending"]]
    return dict(
        schema=read.SCHEMA,
        interval=False,
        bits=8,
        input=small(),
        chosen=[3, 0],
        cuts=[],
        tree=tree,
    )


def cloned(obj):
    return read.decode(read.encoded(obj))


@contextmanager
def files(data):
    """Use unique files only. The solver expects an absent output."""
    with NamedTemporaryFile() as source:
        source.write(read.encoded(data))
        source.flush()
        path = Path(source.name + ".json")
        if path.exists() or path.is_symlink():
            raise FileExistsError(path)
        try:
            yield Path(source.name), path
        finally:
            path.unlink(missing_ok=True)


def run(name, *args, fail=False, digits=None):
    script = Path(__file__).resolve().with_name(name + ".py")
    exe = [sys.executable, "-BSO"]
    if digits:
        exe.extend(["-X", f"int_max_str_digits={digits}"])
    p = subprocess.run([*exe, script, *map(str, args)], capture_output=True, text=True)
    if fail:
        if p.returncode == 0 or p.stdout or "Traceback" in p.stderr:
            raise AssertionError(p)
        return p.stderr
    if p.returncode or p.stderr:
        raise AssertionError(p)
    return p.stdout


class ResumeTests(unittest.TestCase):
    def test_imported_frontier(self):
        p = small()
        for mixed in (True, False):
            data = mixed_frontier(mixed)
            report = read.verify(p, data)
            self.assertFalse(report["complete"])
            if not mixed:
                self.assertGreater(report["log_K"]["minimum"][0], 0)
            for steps in (0, 1, 2, 3, 8, -1):
                s = solve.Search(p, 8, cloned(data))
                first = s.run(steps)
                if not steps:
                    self.assertEqual(first, data)
                read.verify(p, first)
                result = solve.Search(p, 8, cloned(first)).run(-1)
                self.assertEqual(result["chosen"], [2, 1])
                self.assertTrue(read.verify(p, result, exact=True)["exact_choice"])
                if steps < 0:
                    self.assertEqual(result, first)

    def test_wrong_precision(self):
        p = small()
        d = solve.Search(p, 8).run()
        self.assertTrue(read.verify(p, d, bits=8, complete=True)["complete"])
        for bits in (9, 0, True, "8", 4097):
            with self.assertRaises(ValueError):
                read.verify(p, d, bits=bits)
        for bits, mode in ((9, False), (8, True)):
            with self.assertRaises(ValueError):
                solve.Search(p, bits, d, mode)

    def test_strict_line_at_choice(self):
        for k, q in product((3, 4, 6), (2, 3, 10**12 + 1)):
            p = {"k": k, "q": q, "sites": [[-1, k * q - 2], [1, 2]]}
            proof = solve.Search(p, 70).run()
            r = read.verify(p, proof, exact=True, bits=70)
            self.assertEqual([u[1] for u in r["rows"]], [0] * (k - 2) + [1, 1])

    def test_close_distinct_costs(self):
        # At 48 bits a valid narrow interval may still choose a worse allocation.
        p = dict(k=3, q=2, sites=[["-1e-25", 1], ["1e-25", 2]], degrees=[0, 1, 2])
        low = solve.Search(p, 48).run()
        l = read.verify(p, low, complete=True)
        self.assertFalse(l["exact_choice"])
        self.assertEqual(l["rows"], [[0, 0], [1, 0], [0, 2]])
        with self.assertRaises(ValueError):
            read.verify(p, low, exact=True)
        good = read.verify(p, solve.Search(p, 96).run(), exact=True)
        self.assertEqual(good["log_K"]["minimum"], [0, 0])
        self.assertEqual(good["rows"], [[0, 0], [0, 1], [1, 1]])

    def test_lazy_unit(self):
        n = 12
        p = dict(k=n, q=1, sites=[[i, 1] for i in range(n)])
        with (
            patch.object(solve, "coordinates", side_effect=AssertionError),
            patch.object(
                read.Model,
                "_constraints",
                new_callable=unittest.mock.PropertyMock,
                side_effect=AssertionError,
            ),
        ):
            d = solve.Search(p, 8).run()
            self.assertEqual(d["tree"], ["unit"])
            self.assertTrue(read.verify(p, d, exact=True)["exact_choice"])
            self.assertEqual(solve.Search(p, 8, cloned(d)).run(), d)

    def test_reflected_endpoint_pairs(self):
        for h, peaks_at_end in (("1/16", True), ("1/15", True), ("1/17", False), (0, False)):
            # The quadratic in x^2 switches its larger endpoint at h=1/16.
            p = dict(k=2, q=3, degrees=[2, 1], quadratics=[["-3/4", h, 1], ["3/4", h, 2]])
            m = read.Model(p, 48)
            self.assertEqual(read.plain_unit(m, (1, 1)), peaks_at_end)
        p = dict(k=2, q=3, degrees=[2, 1], quadratics=[["-3/4", "1/16", 1], ["3/4", "1/16", 2]])
        m = read.Model(p, 48)
        self.assertTrue(read.plain_unit(m, (1, 1)))
        self.assertFalse(read.plain_unit(m, (0, 2)))

    def test_power_cancellation(self):
        terms = Counter({12: 10**100, 3: -(10**100), 2: -2 * (10**100)})
        self.assertTrue(read.equal_product(terms))
        for delta in (-1, 1):
            v = terms.copy()
            v[2] += delta
            self.assertFalse(read.equal_product(v))
        for a, b, c, d in product(range(1, 6), repeat=4):
            x = Counter()
            read.add_ratio(x, Q(a, b), 2)
            read.add_ratio(x, Q(c, d), -3)
            self.assertEqual(read.equal_product(x), Q(a, b) ** 2 == Q(c, d) ** 3)

    def test_squared_heights(self):
        p = dict(k=2, q=4, quadratics=[[0, 2], [-1, "1/7", 1], [1, "1/7", 1], ["3/4", 4]])
        d = solve.Search(p, 32).run()
        r = read.verify(p, d, complete=True)
        self.assertEqual(r["degrees"], [4, 4])
        with self.assertRaises(ValueError):
            read.verify(p | {"sites": p["quadratics"]}, d)
        for mistake in (
            p | {"quadratics": [[0, -1, 1]]},
            p | {"quadratics": [[0, 1, 1], [0, "2/2", 1]]},
            p | {"sites": [[0, 1]]},
        ):
            with self.assertRaises(ValueError):
                solve.Search(mistake)

    def test_interrupt_and_external_change(self):
        p = small()
        with files(p) as (source, file):
            state = mixed_frontier(True)
            new = solve.Search(p, 8, cloned(state)).run()
            log = solve.Journal(file, p, False, source)
            log.save(state)
            previous = file.read_bytes()
            with patch.object(os, "fsync", side_effect=OSError("interrupted")):
                with self.assertRaises(OSError):
                    log.save(new)
            self.assertEqual(file.read_bytes(), previous)
            with self.assertRaises(ValueError):
                log.save(new | {"bits": False})
            self.assertEqual(file.read_bytes(), previous)
            before = source.read_bytes()
            source.write_text("{}\n")
            with self.assertRaises(ValueError):
                log.save(new)
            source.write_bytes(before)
            self.assertEqual(file.read_bytes(), previous)
            file.write_text("external edit\n")
            with self.assertRaises(ValueError):
                log.save(new)
            self.assertEqual(file.read_text(), "external edit\n")
            with self.assertRaises(ValueError):
                solve.Journal(source, p, True, source)
            with self.assertRaises(ValueError):
                solve.Journal(file, p, False, source)

    def test_command_line_resume(self):
        p = small()
        with files(p) as (src, dst):
            old = mixed_frontier(False)
            data = json.dumps(old, indent=2).encode()
            dst.write_bytes(data)
            args = [src, dst, "--resume", "--bits", 8, "--json"]
            r = json.loads(run("price_solve", *args, "--steps", 0))
            self.assertEqual(r, read.verify(p, old))
            self.assertEqual(data, dst.read_bytes())
            result = json.loads(run("price_solve", *args, "--steps", -1))
            self.assertTrue(result["exact_choice"])
            self.assertEqual(
                result,
                json.loads(run("price_check", src, dst, "--exact", "--bits", 8, "--json")),
            )
            ready = dst.stat().st_ino
            run("price_solve", *args)
            self.assertEqual(ready, dst.stat().st_ino)
            run("price_check", src, dst, "--bits", 9, fail=True)
            for flag, value in (("--steps", -2), ("--every", 0)):
                run("price_solve", *args, flag, value, fail=True)
                self.assertEqual(ready, dst.stat().st_ino)

    def test_tables_write_once(self):
        with files(small()) as (_, dst):
            with patch.object(os, "fsync", side_effect=OSError("interrupted")):
                with self.assertRaises(OSError):
                    write_once(dst, "a,b\n")
            self.assertFalse(dst.exists())
            write_once(dst, "a,b\n")
            initial = dst.stat().st_ino
            write_once(dst, "a,b\n")
            with self.assertRaises(ValueError):
                write_once(dst, "c,d\n")
            self.assertEqual(initial, dst.stat().st_ino)
            self.assertEqual(dst.read_text(), "a,b\n")

    def test_integer_limits(self):
        p = {"k": 2, "q": 1, "sites": [[-1, 1], ["1e-500", 1]]}
        with files(p) as (source, file):
            args = [source, file, "--bits", 8, "--steps", 0]
            message = run("price_solve", *args, digits=640, fail=True)
            self.assertIn("int_max_str_digits", message)
            self.assertFalse(file.exists())
            run("price_solve", *args, digits=2000)
            run("price_check", source, file, "--json", digits=2000)
        n = 10**640 - 1
        one = dict(k=2, q=n, sites=[[0, n]])
        with files(one) as (source, file):
            doc = dict(
                schema=read.SCHEMA,
                input=one,
                interval=False,
                bits=8,
                chosen=[0],
                cuts=[],
                tree=["unit"],
            )
            file.write_bytes(read.encoded(doc))
            for flag in [[], ["--json"]]:
                message = run("resources", source, file, *flag, fail=True, digits=640)
                self.assertIn("derived degree", message)
            r = json.loads(run("resources", source, file, "--json", digits=650))
            self.assertEqual((r["response_degree"], r["query_depth_upper"]), (2 * n, 2 * n))


if __name__ == "__main__":
    unittest.main(verbosity=2)
