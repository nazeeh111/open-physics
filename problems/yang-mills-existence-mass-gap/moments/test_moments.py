"""Exact synthetic cross-checks. Run with python3 -I -S moments/test_moments.py."""

import json
import runpy
import subprocess
import sys
import unittest
from copy import deepcopy
from fractions import Fraction as Q
from itertools import pairwise, product
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check
from solve import solve


def example(name):
    return check.read(HERE / "examples" / (name + ".json"))


def verify(raw):
    return check.verify(raw, solve(raw))


def minors(m, cap):
    """Independent principal-minor formulas through order four, normalized m0=1."""

    def two(a, b, c):
        return min(a, c, a * c - b * b) >= 0

    degree = len(m) - 1
    if not degree:
        return True
    a = m[1]
    if degree == 1:
        return 0 <= a <= cap
    b = m[2]
    if degree == 2:
        return b >= a * a and b <= cap * a
    c = m[3]
    if degree == 3:
        return two(a, b, c) and two(cap - a, cap * a - b, cap * b - c)
    d = m[4]
    determinant = b * d + 2 * a * b * c - c * c - a * a * d - b**3
    return (
        b >= a * a
        and d >= b * b
        and two(b, c, d)
        and determinant >= 0
        and two(cap * a - b, cap * b - c, cap * c - d)
    )


class TestMoments(unittest.TestCase):
    def test_exhaustive_quarter_grid(self):
        grid = [Q(i, 4) for i in range(5)]
        count = 0
        for degree in range(5):
            for values in product(grid, repeat=degree):
                m = (Q(1), *values)
                for cap in [Q(0), Q(1, 2), Q(1)]:
                    raw = {"moments": list(map(str, m)), "cutoff": str(cap)}
                    self.assertEqual(
                        verify(raw)["status"] == "compatible", minors(m, cap), raw
                    )
                    count += 1
        self.assertEqual(count, 2343)

    def test_consecutive_ratios_do_not_suffice(self):
        raw = example("ratios")
        m = list(map(Q, raw["moments"]))
        self.assertEqual(max(b / a for a, b in pairwise(m)), Q(7, 10))
        packet = solve(raw)
        self.assertEqual(check.verify(raw, packet)["status"], "excluded")
        self.assertEqual(packet["exclusion"]["pairing"], "-9/1280")
        # A non-unique separator is allowed. Scaling p by -2 multiplies the pairing by 4.
        packet["exclusion"].update(polynomial=["3/8", -2], pairing="-9/320")
        self.assertEqual(check.verify(raw, packet)["status"], "excluded")

    def test_tail_sum_can_sharpen_the_endpoint(self):
        raw = example("boundary")
        self.assertEqual(verify(raw)["realized_at"], "3/4")
        # The extra tail constraint supplies a second independent Gram column.
        short = {"moments": [1, "1/2"], "cutoff": "3/4"}
        self.assertEqual(verify(short)["moment_rank"], 1)
        self.assertEqual(verify({**short, "tail_sum": "5/3"})["moment_rank"], 2)
        raw["cutoff"] = "74999999999999999999/100000000000000000000"
        self.assertEqual(verify(raw)["status"], "excluded")
        del raw["tail_sum"]
        raw["cutoff"] = "5/8"
        self.assertEqual(verify(raw)["realized_at"], "5/8")
        raw["cutoff"] = "3/5"
        self.assertEqual(verify(raw)["status"], "excluded")
        # With a tail sum, the endpoint at 1 would allow a spurious transformed atom.
        with self.assertRaisesRegex(ValueError, "strictly below"):
            verify({"moments": [1, 0], "tail_sum": 1, "cutoff": 1})

    def test_continuous_example_straddles_exact_larger_root(self):
        raw = example("edge")
        result = verify(raw)
        lo, hi = (Q(result[k]) for k in ("excluded_through", "realized_at"))
        self.assertGreater(lo, Q(2, 3))
        self.assertLess(10 * lo * lo - 12 * lo + 3, 0)
        self.assertGreater(10 * hi * hi - 12 * hi + 3, 0)
        self.assertLessEqual(hi - lo, Q(raw["cutoff"]) / 2 ** raw["bits"])
        # Three distinct nodes include zero, so the operator itself has rank two.
        self.assertEqual((result["dimension"], result["moment_rank"]), (3, 3))

    def test_moment_rank_is_independent_of_redundant_realization_states(self):
        for raw, start, poles, rank in [
            ({"moments": [1, 0, 0], "cutoff": 1}, [1, 0], [0, 1], 1),
            (
                {"moments": [1, "1/2"], "tail_sum": 1, "cutoff": "1/2"},
                [1, 1],
                ["1/2", "1/2"],
                1,
            ),
            ({"moments": [0], "cutoff": 0, "bits": 48}, [0], [0], 0),
        ]:
            packet = solve(raw)
            summary = check.verify(raw, packet)
            self.assertEqual(
                (summary["dimension"], summary["moment_rank"]), (rank, rank)
            )
            packet["realization"] = {
                "at": raw["cutoff"],
                "weights": [1] * len(start),
                "start": start,
                "operator": [
                    [a if i == j else 0 for j in range(len(poles))]
                    for i, a in enumerate(poles)
                ],
            }
            result = check.verify(raw, packet)
            self.assertEqual(
                (result["dimension"], result["moment_rank"]), (len(start), rank)
            )
            # A redundant state still has to satisfy the entire operator bound.
            packet["realization"]["operator"][-1][-1] = 2
            with self.assertRaisesRegex(ValueError, "negative direction"):
                check.verify(raw, packet)

    def test_zero_rank_singletons_and_singular_data(self):
        for m, cap, expected in [
            ([0], 0, "compatible"),
            ([0, 0, 0], 0, "compatible"),
            ([1, 0, 0], 0, "compatible"),
            ([1, 1, 1], 1, "compatible"),
            ([0, 1, 1], 1, "excluded"),
            ([-1], 0, "excluded"),
            ([1, 0, 1], 0, "excluded"),
            ([1, 0, 0, 1], 1, "excluded"),
        ]:
            self.assertEqual(
                verify({"moments": m, "cutoff": cap, "bits": 4})["status"], expected
            )
        for length in range(4, 14):
            m = [str((Q(1, 5) ** i + Q(4, 5) ** i) / 2) for i in range(length)]
            for extra in ({}, {"tail_sum": "17/8"}):
                raw = {"moments": m, "cutoff": "4/5", **extra}
                self.assertEqual(verify(raw)["dimension"], 2)
                self.assertEqual(
                    verify({**raw, "cutoff": "79/100"})["status"], "excluded"
                )

    def test_existing_tail_weights_have_independent_positive_remainders(self):
        # Only the tail mass is taken from the prior control. Reconstruct both
        # finite measures without using its linear solver or recovered weights.
        prior = runpy.run_path(str(HERE.parent / "spectral_control.py"))["example"]
        for order in (0, 2, 4, 8):
            nodes = [Q(1, i) for i in range(2, order + 5)]
            tail_sum = sum(x / (1 - x) for x in nodes) / len(nodes)
            epsilon = prior(order)
            self.assertGreater(epsilon, 0)
            for amount in (Q(0), epsilon):
                moments = []
                for k in range(order + 2):
                    original = sum(x**k for x in nodes) / len(nodes)
                    tail = sum(
                        Q(3 * (-1) ** i * comb(k, i), 2 ** (i + 2) - 1)
                        for i in range(k + 1)
                    )
                    moments.append(str(original - amount * tail))
                result = verify(
                    {
                        "moments": moments,
                        "tail_sum": str(tail_sum - 2 * amount),
                        "cutoff": "1/2",
                        "bits": 12,
                    }
                )
                self.assertEqual(result["status"], "compatible")
                self.assertLessEqual(Q(result["realized_at"]), Q(1, 2))

    def test_independent_operator_and_tail_sum(self):
        # Use a diagonal spectral realization, independent of the producer's polynomial basis.
        raw = example("boundary") | {"bits": 0}
        witness = {
            "at": "3/4",
            "weights": ["2/3", 2],
            "start": [1, 1],
            "operator": [["1/4", 0], [0, "3/4"]],
        }
        packet = {
            "format": check.FORMAT,
            "status": "compatible",
            "request_sha256": check.digest(raw),
            "realization": witness,
            "exclusion": None,
        }
        self.assertEqual(check.verify(raw, packet)["dimension"], 2)
        changed = {**raw, "tail_sum": "5/4"}
        packet["request_sha256"] = check.digest(changed)
        with self.assertRaisesRegex(ValueError, "tail sum"):
            check.verify(changed, packet)

    def test_changes_cannot_certify_a_bound(self):
        for name, path, replacement in [
            ("ratios", ["exclusion", "pairing"], 0),
            ("ratios", ["exclusion", "polynomial"], [1]),
            ("ratios", ["exclusion", "factor"], "x"),
            ("ratios", ["exclusion", "at"], "2/3"),
            ("ratios", ["exclusion", "polynomial"], [1, 2, 3, 4]),
            ("edge", ["realization", "start", 0], False),
            ("edge", ["realization", "start", 0], 2),
            ("edge", ["realization", "weights", 0], -1),
            ("edge", ["realization", "operator", 0, 1], 1),
            ("edge", ["realization", "operator", 0, 0], -1),
            ("edge", ["realization", "at"], "1/2"),
            ("edge", ["realization", "at"], "15/16"),
            ("edge", ["exclusion"], None),
            ("edge", ["request_sha256"], "0" * 64),
            ("boundary", ["status"], "excluded"),
        ]:
            raw = example(name)
            packet = deepcopy(solve(raw))
            target = packet
            for key in path[:-1]:
                target = target[key]
            target[path[-1]] = replacement
            with (
                self.subTest(path=path, replacement=replacement),
                self.assertRaises(ValueError),
            ):
                check.verify(raw, packet)

    @unittest.skipUnless(hasattr(sys, "get_int_max_str_digits"), "CPython digit limit")
    def test_short_inputs_can_exceed_the_conversion_limit_on_either_path(self):
        # Use a deliberately low child-process threshold and a bounded ten-term example.
        p = 10**16
        m = [str(Q(1, i + 1) + Q(p + 1, p * (i + 1) + 1)) for i in range(10)]
        child = [sys.executable, "-B", "-I", "-S", "-O"]
        limited = [*child, "-X", "int_max_str_digits=640"]
        with TemporaryDirectory() as temp:
            path = Path(temp) / "terms.json"
            path.write_text(json.dumps({"moments": m, "cutoff": 1}))
            certificate = subprocess.run(
                [*child, HERE / "solve.py", path],
                text=True,
                capture_output=True,
                check=True,
            ).stdout
            for args in ([HERE / "solve.py", path], [HERE / "check.py", path, "-"]):
                failed = subprocess.run(
                    [*limited, *args],
                    input=certificate,
                    text=True,
                    capture_output=True,
                    check=False,
                )
                self.assertEqual((failed.returncode, failed.stdout), (2, ""))
                self.assertIn("No verdict", failed.stderr)
                self.assertIn("int_max_str_digits", failed.stderr)
                self.assertNotIn("Traceback", failed.stderr)

    def test_isolated_cli_and_failed_inputs(self):
        program = [sys.executable, "-B", "-I", "-S", "-O"]
        request = HERE / "examples/ratios.json"
        proc = subprocess.run(
            [*program, HERE / "solve.py", request], capture_output=True, check=True
        )
        good = json.loads(proc.stdout)
        bad = deepcopy(good)
        bad["exclusion"]["polynomial"] = [0]
        for packet, code in [(good, 0), (bad, 2)]:
            result = subprocess.run(
                [*program, HERE / "check.py", request, "-"],
                input=json.dumps(packet),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(result.returncode, code)
            if code:
                self.assertEqual(result.stdout, "")
                self.assertNotIn("Traceback", result.stderr)
        for text in [
            '{"moments":[1,0.1],"cutoff":1}',
            '{"moments":[true],"cutoff":0}',
            '{"moments":["1/0"],"cutoff":1}',
            '{"moments":[],"cutoff":1}',
            '{"moments":[1],"cutoff":0,"cutoff":1}',
            '{"moments":[1],"cutoff":1,"bits":true}',
        ]:
            result = subprocess.run(
                [*program, HERE / "solve.py", "-"],
                input=text,
                text=True,
                capture_output=True,
                check=False,
            )
            self.assertEqual((result.returncode, result.stdout), (2, ""))
            self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
