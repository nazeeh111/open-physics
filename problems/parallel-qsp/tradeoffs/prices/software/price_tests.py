"""Regression tests for the degree-capped polynomial allocation certificates.

Run python3 -BSO price_tests.py beside price_check.py and price_solve.py.
Use --source DIR to select another directory containing the same modules.
The --extended option includes additional small problems and candidate changes.
Only the Python standard library is required. The tests do not write files.
"""

import argparse
import sys
import unittest
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from importlib import import_module
from itertools import permutations, product
from math import ceil, comb, prod
from pathlib import Path
from random import Random


def load(source):
    global reader, solver
    sys.path.insert(0, str(source))
    reader = import_module("price_check")
    solver = import_module("price_solve")


extended = False


def problem(k, q, sites, degrees=None):
    result = dict(k=k, q=q, sites=sites)
    if degrees is not None:
        result["degrees"] = degrees
    return result


def endpoints(k, q, u, v, degrees=None):
    return problem(k, q, [[-1, u], [1, v]], degrees)


def coordinates(instance):
    return tuple((Q(a[0]), abs(Q(a[1])) if len(a) == 3 else Q(0)) for a in instance["sites"])


def sizes(instance):
    return tuple(row[-1] for row in instance["sites"])


def certificate(instance, chosen, tree, bits=8, cuts=()):
    return dict(
        input=instance,
        schema=reader.SCHEMA,
        interval=False,
        bits=bits,
        chosen=chosen,
        tree=tree,
        cuts=list(cuts),
    )


def reload_document(proof):
    return reader.decode(reader.dump(proof).encode("utf-8"))


def examples(extended):
    yield endpoints(2, 1, 1, 1)
    yield endpoints(2, 3, 3, 3)
    yield endpoints(2, 2, 1, 1, [2, 0])
    yield endpoints(2, 4, 4, 3)
    yield endpoints(3, 2, 5, 1)
    yield endpoints(3, 3, 7, 2)
    yield endpoints(3, 4, 4, 5, [4, 2, 3])
    yield endpoints(3, 4, 3, 6, [3, 3, 3])
    yield endpoints(4, 4, 5, 4, [3, 0, 4, 2])
    yield endpoints(4, 6, 6, 6, [2, 4, 6, 0])
    yield endpoints(5, 2, 9, 1)
    yield endpoints(6, 1, 3, 3)
    yield problem(4, 5, [["-1/4", 9]], [0, 1, 5, 3])
    yield problem(3, 3, [["-2/3", 4], ["7/10", 3], ["1/5", "-1/7", 1]])
    yield problem(3, 3, [["-2/3", 3], ["7/10", 2], ["1/5", "-1/7", 1]], [3, 2, 1])
    yield problem(3, 2, [["-1/2", 2], ["1/2", 2], [0, 2]])
    yield problem(3, 4, [["-1/2", 1], ["1/2", 1], [0, "2/3", 1]])
    if not extended:
        return
    rng = Random(192351)
    sites = [(Q(i, 10), Q(j, 7)) for i in range(-7, 8) for j in range(4)]
    for index in range(36):
        k = 2 + index % 3
        count = 2 if k == 4 else rng.randint(2, 3)
        z = [[str(a), str(b), rng.randint(1, 3)] for a, b in rng.sample(sites, count)]
        n = sum(item[-1] for item in z)
        q = rng.randint(ceil(Q(n, k)), n - 1)
        prescribed = None
        if index % 2:
            prescribed = [0] * k
            for _ in range(n):
                free = [i for i in range(k) if prescribed[i] < q]
                prescribed[rng.choice(free)] += 1
        yield problem(k, q, z, prescribed)


def distribute(total, k, cap):
    """All ways to distribute one site among k labeled slots."""
    if k == 1:
        if total <= cap:
            yield (total,)
        return
    for start in range(max(0, total - cap * (k - 1)), min(total, cap) + 1):
        for tail in distribute(total - start, k - 1, cap):
            yield (start,) + tail


def multiply(a, b):
    result = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return result


@lru_cache(None)
def norm_squared(sites, row):
    """Use closed form for endpoints, and exact Bernstein bounds elsewhere."""
    if not any(row):
        return Q(1)
    if sites == ((-1, 0), (1, 0)):
        u, v = row
        return Q((2 * u) ** u * (2 * v) ** v, (u + v) ** (u + v)) ** 2
    # Expand the squared modulus on x=2t-1, 0 <= t <= 1. For every test
    # example outside the closed form, prove that an endpoint is maximal.
    p = [Q(1)]
    for (a, b), m in zip(sites, row, strict=True):
        for _ in range(m):
            p = multiply(p, [(1 + a) ** 2 + b * b, -4 * (1 + a), 4])
    bound = max(p[0], sum(p))
    n = len(p) - 1
    first = [sum(p[i] * comb(j, i) / comb(n, i) for i in range(j + 1)) for j in range(n + 1)]
    todo = [(first, 14)]
    while todo:
        values, depth = todo.pop()
        if max(values) <= bound:
            continue
        if depth == 0:
            raise ArithmeticError("endpoint bound has not been certified")
        left, right = [], []
        while values:
            left.append(values[0])
            right.append(values[-1])
            values = [(x + y) / 2 for x, y in zip(values, values[1:])]
        todo += [(left, depth - 1), (right[::-1], depth - 1)]
    return bound


def enumerate_costs(instance):
    k, q = instance["k"], instance["q"]
    sites, totals = coordinates(instance), sizes(instance)
    full = norm_squared(sites, totals)
    result = {}
    for columns in product(*(distribute(n, k, q) for n in totals)):
        rows = tuple(zip(*columns, strict=True))
        degree = list(map(sum, rows))
        if max(degree) > q or degree != instance.get("degrees", degree):
            continue
        result[rows] = prod(norm_squared(sites, row) for row in rows) / full
    return result


@lru_cache(None)
def atanh(z):
    """Rational lower and upper bounds for 0 <= z <= 1/3."""
    power, total, terms = z, Q(0), 36
    for j in range(terms):
        total += power / (2 * j + 1)
        power *= z * z
    return total, total + power / ((2 * terms + 1) * (1 - z * z))


@lru_cache(None)
def half_log(x):
    if x < 1:
        lo, hi = half_log(1 / x)
        return -hi, -lo
    exponent = x.numerator.bit_length() - x.denominator.bit_length()
    if x < 1 << exponent:
        exponent -= 1
    y = x / (1 << exponent)
    a, b = atanh((y - 1) / (y + 1))
    c, d = atanh(Q(1, 3))
    return a + exponent * c, b + exponent * d


def flatten(rows):
    return [value for row in rows[:-1] for value in row]


def nearby(fractional, rows):
    for old, new in zip(fractional, rows, strict=True):
        if abs(sum(old) - sum(new)) >= 1:
            return False
        if any(abs(u - v) >= 1 for u, v in zip(old, new, strict=True)):
            return False
    return True


class AllocationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if "reader" not in globals():
            load(Path(__file__).resolve().parent)

    def check_bound(self, interval, power, square):
        lo, hi = interval
        a, b = half_log(square)
        self.assertLessEqual(Q(lo, 1 << power), a)
        self.assertGreaterEqual(Q(hi, 1 << power), b)

    def check_report(self, instance, proof, costs, report):
        sites, totals = coordinates(instance), sizes(instance)
        rows = tuple(map(tuple, report["rows"]))
        self.assertIn(rows, costs)
        self.assertEqual(flatten(rows), proof["chosen"])
        self.assertEqual(list(map(sum, rows)), report["degrees"])
        log_k = report["log_K"]
        power = log_k["denominator_power"]
        optimum = min(costs.values())
        self.check_bound(log_k["chosen"], power, costs[rows])
        self.check_bound(log_k["minimum"], power, optimum)
        norm = report["log_norms"]
        self.assertEqual(norm["denominator_power"], power)
        self.check_bound(norm["product"], power, norm_squared(sites, totals))
        for row, pair in zip(rows, norm["factors"], strict=True):
            self.check_bound(pair, power, norm_squared(sites, row))
        if report["exact_choice"]:
            self.assertTrue(report["complete"])
            self.assertEqual(optimum, costs[rows])
        if report["complete"]:
            self.assertFalse(report["nodes"]["pending"])
            low, high = log_k["minimum"]
            self.assertLessEqual((high - low) << proof["bits"], 1 << power)
        elif report["nodes"]["pending"]:
            self.assertEqual(log_k["minimum"][0], 0)

    def test_enumeration(self):
        counts, classes, statuses = Counter(), Counter(), Counter()
        tables = 0
        for index, p in enumerate(examples(extended)):
            costs = enumerate_costs(p)
            self.assertTrue(costs)
            tables += len(costs)
            bits = (8, 16, 32, 48)[index % 4]
            model = reader.Model(p, bits)
            survivors = []
            labels = {tuple(sorted(table)): value for table, value in costs.items()}
            for table, price in costs.items():
                order = [row[model.anchor] for row in table]
                if model.symmetric and order != sorted(order):
                    with self.assertRaises(ValueError):
                        model.row(flatten(table))
                    continue
                x = model.row(flatten(table))
                self.assertEqual(model.rows(x), table)
                self.assertTrue(all(reader.dot(a, x) == b for a, b in model.fixed))
                for equiv in model.equivalents(x):
                    self.assertEqual(labels[equiv], price)
                survivors.append(table)
            self.assertEqual(min(costs.values()), min(costs[t] for t in survivors))
            for mode in [False, True]:
                with self.subTest(case=p, interval=mode):
                    state = solver.Search(p, bits, interval=mode)
                    for steps in (0, 1):
                        draft = reload_document(state.run(steps))
                        self.check_report(p, draft, costs, reader.verify(p, draft))
                        state = solver.Search(p, bits, draft, mode)
                    proof = reload_document(state.run(1500))
                    report = reader.verify(p, proof, complete=True)
                    self.check_report(p, proof, costs, report)
                    if extended:
                        scale = 1 << (model.b + model.extra)
                        full = norm_squared(coordinates(p), sizes(p))
                        for probes in proof["cuts"]:
                            a, c = model.plane(*(Q(x, y) for x, y in probes))
                            for table in survivors:
                                price = Q(reader.dot(a, flatten(table)) + c, scale)
                                low, _ = half_log(costs[table] * full)
                                self.assertLessEqual(price, low)
                    counts.update(report["nodes"])
                    classes["exact" if report["exact_choice"] else "interval"] += 1
                    for table in survivors if extended else survivors[:1]:
                        trial = proof | {"chosen": flatten(table)}
                        try:
                            outcome = reader.verify(p, trial)
                        except ValueError:
                            statuses["rejected"] += 1
                            continue
                        self.check_report(p, trial, costs, outcome)
                        label = "partial"
                        if outcome["complete"]:
                            label = "exact" if outcome["exact_choice"] else "interval"
                        statuses[label] += 1
        print("Ordered allocations", tables, "finished proofs", dict(classes))
        print("Final tree nodes", dict(counts))
        print("Candidate substitutions", dict(statuses))

    def test_completion_levels(self):
        # The selected allocation has higher cost but lies within the
        # requested eight-bit log interval. Exact verification must reject.
        p = problem(3, 3, [["-1/10000", 7], ["1/10000", 2]])
        x, y, step = [3, 0, 3, 0], [3, 0, 2, 1], [0, 0, 1, -1]
        proof = certificate(p, x, ["line", y, step])
        report = reader.verify(p, proof, complete=True)
        costs = enumerate_costs(p)
        self.check_report(p, proof, costs, report)
        self.assertGreater(costs[tuple(map(tuple, report["rows"]))], min(costs.values()))
        self.assertFalse(report["exact_choice"])
        with self.assertRaises(ValueError):
            reader.verify(p, proof, exact=True)
        with self.assertRaises(ValueError):
            reader.verify(p, proof | {"bits": 48}, complete=True)
        for bad in [
            ["line", x, [2 * v for v in step]],
            ["line", x, [0, 0, 1, 1]],
            ["unit"],
            ["one", x],
            ["fix", step, True, ["pending"], ["pending"], ["pending"]],
            ["cut", [0] * 4, 0, ["pending"], ["pending"]],
            ["no", []],
            ["no", [[0, -1]]],
            ["no", [[-1, 1]]],
            ["pending", True],
            ["pending", 0],
            ["pending", 9],
        ]:
            with self.assertRaises(ValueError):
                reader.verify(p, proof | {"tree": bad})
        for node in [["pending"], ["pending", 1], ["pending", 8]]:
            partial = proof | {"tree": node}
            self.assertFalse(reader.verify(p, partial)["complete"])
            with self.assertRaises(ValueError):
                reader.verify(p, partial, complete=True)

    def test_contradictions(self):
        p = endpoints(3, 2, 5, 1)
        proof = solver.Search(p, bits=8, interval=True).run(10)
        self.assertEqual(proof["tree"][0], "no")
        outcome = reader.verify(p, proof, complete=True)
        self.assertFalse(outcome["exact_choice"])
        with self.assertRaises(ValueError):
            reader.verify(p, proof, exact=True)
        with self.assertRaises(ValueError):
            reader.verify(p, proof | {"interval": False})
        for bad_cut in [proof["cuts"][0][:-1], [[1, 1]] * 3, [[0, 2]] * 3, [[2, 1]] * 3]:
            with self.assertRaises(ValueError):
                reader.verify(p, proof | {"cuts": [bad_cut]})
        for weight in (True, 0, -1):
            changed = reload_document(proof)
            changed["tree"][1][0][1] = weight
            with self.assertRaises(ValueError):
                reader.verify(p, changed)
        for rhs, expected in [(-1, True), (0, False), (7, False)]:
            self.assertIs(
                reader.contradiction(["no", [[-1, 1]]], [], [((1,), rhs)], 1, 8), expected
            )
        with self.assertRaises(ValueError):
            reader.contradiction(["no", [[-1, 1]]], [], [((1,), 8)], 1, 8)

    def test_prescribed_degrees(self):
        p = endpoints(3, 3, 2, 4, [3, 3, 0])
        m = reader.Model(p, 8)
        self.assertFalse(m.symmetric)
        self.assertEqual(m.rows(m.row([2, 1, 0, 3])), ((2, 1), (0, 3), (0, 0)))
        for x in ([2, 2, 0, 2], [1, 2, 2, 1], [0, 2, 1, 2], [1, 2, 0, 1]):
            with self.assertRaises(ValueError):
                m.row(x)
        for bad in ([3, 2, 0], [1, 1, 4], [2, 2], [True, 2, 3], [-1, 4, 3]):
            with self.assertRaises(ValueError):
                reader.Model(p | {"degrees": bad}, 8)
        for bad in (1, 257, True):
            with self.assertRaises(ValueError):
                reader.Model(p | {"k": bad}, 8)
        constrained = endpoints(3, 5, 2, 4, [2, 2, 2])
        self.assertTrue(reader.Model(constrained, 8).symmetric)
        unit = endpoints(4, 6, 6, 6, [2, 4, 6, 0])
        proof = solver.Search(unit, 8).run(0)
        self.assertEqual(proof["tree"], ["unit"])
        self.assertEqual(reader.verify(unit, proof, exact=True)["log_K"]["minimum"], [0, 0])
        wide = problem(256, 1, [[0, 1]], [1] + [0] * 255)
        only = solver.Search(wide, 8).run(0)
        self.assertEqual(reader.verify(wide, only, exact=True)["degrees"], wide["degrees"])

    def test_rounding(self):
        rng = Random(124)
        for p in examples(False):
            model = reader.Model(p, 8)
            tables = list(enumerate_costs(p))
            for _ in range(5):
                a, b = rng.choices(tables, k=2)
                x = [Q(3 * u + 8 * v, 11) for u, v in zip(flatten(a), flatten(b), strict=True)]
                fractional = model.rows(x)
                candidate = model.rows(solver.round_row(model, x))
                self.assertIn(candidate, tables)
                options = permutations(candidate) if model.symmetric else (candidate,)

                self.assertTrue(any(nearby(fractional, rows) for rows in options))

    def test_margin(self):
        for k, n in [(2, 2), (3, 3), (5, 5), (10, 9), (24, 15), (256, 3), (256, 256)]:
            p = endpoints(k, 1, n // 2, n - n // 2)
            m = reader.Model(p, 16)
            rows = [(0, 0)] * (k - n) + [(0, 1)] * (n - n // 2) + [(1, 0)] * (n // 2)
            rows.sort(key=lambda row: row[m.anchor])
            x = m.row(flatten(rows))
            lo, hi, *probes = m.value(x)
            a, c = m.plane(*probes)
            self.assertLessEqual(hi - lo, 2 * min(k, n))
            self.assertGreater(reader.dot(a, x) + c, (hi - m.margin) << m.extra)
            self.assertLessEqual(4 * m.margin * n + 2, 1 << (m.b - m.bits))

    def test_resumption(self):
        p = endpoints(2, 3, 3, 3)
        x = [2, 1]
        for initial in [
            certificate(p, x, ["pending"]),
            certificate(p, [3, 0], ["line", x, [-1, 1]]),
            certificate(
                p,
                x,
                ["fix", [0, 2], 1, ["pending"], ["pending"], ["pending"]],
                cuts=[[[0, 1], [0, 1]]],
            ),
        ]:
            self.assertFalse(reader.verify(p, initial)["complete"])
            state = solver.Search(p, 8, reload_document(initial))
            proof = state.run(64)
            reader.verify(p, proof, complete=True)
            with self.assertRaises(ValueError):
                solver.Search(p, 8, reload_document(initial), interval=True)
            with self.assertRaises(ValueError):
                solver.Search(p, 9, reload_document(initial))

    def test_leaf_rank(self):
        # A rare count of one, with full slots, gives a unique sorted table.
        p = endpoints(3, 2, 5, 1)
        x = [2, 0, 2, 0]
        isolated = certificate(p, x, ["one", x])
        self.assertTrue(reader.verify(p, isolated, exact=True)["exact_choice"])
        with self.assertRaises(ValueError):
            reader.verify(p, isolated | {"tree": ["one", [1, 1, 2, 0]]})
        line_problem = endpoints(3, 3, 7, 2)
        y = [3, 0, 2, 1]
        with self.assertRaises(ValueError):
            reader.verify(line_problem, certificate(line_problem, y, ["one", y]))
        wrong_rank = ["fix", [1, 1, 0, 0], 3, ["pending"], ["one", y], ["pending"]]
        with self.assertRaises(ValueError):
            reader.verify(line_problem, certificate(line_problem, y, wrong_rank))

    def test_integer_splits(self):
        # The sorted rare counts for these three full slots are
        # (0,0,2) or (0,1,1). Separate them by fixing the second count.
        p = endpoints(3, 3, 7, 2)
        m = reader.Model(p, 8)
        v = [0, 0, 0, 1]
        top = m.domain.index((tuple(v), 1))
        n = len(m.domain)
        x, y = [3, 0, 3, 0], [3, 0, 2, 1]
        right = [
            "fix",
            v,
            1,
            ["no", [[n, 1], [n + 1, 1]]],
            ["one", y],
            ["no", [[top, 1], [n + 1, 1]]],
        ]
        tree = ["fix", v, 0, ["no", [[n, 1]]], ["one", x], right]
        proof = certificate(p, y, tree)
        costs = enumerate_costs(p)
        self.check_report(p, proof, costs, reader.verify(p, proof, exact=True))
        incomplete = reload_document(proof)
        incomplete["tree"][5][5] = ["pending"]
        with self.assertRaises(ValueError):
            reader.verify(p, incomplete, complete=True)
        wrong = reload_document(proof)
        wrong["tree"][4][1] = y
        with self.assertRaises(ValueError):
            reader.verify(p, wrong)
        step = [0, 0, 1, -1]
        split = ["cut", v, 1, ["line", y, step], ["no", [[top, 1], [n, 1]]]]
        proof = certificate(p, y, split)
        self.check_report(p, proof, costs, reader.verify(p, proof, exact=True))

    def test_json(self):
        for invalid in (b'{"k":2,"k":2}', b"[1.0]", b"[1e-2]", b"[NaN]", b"[-Infinity]"):
            with self.assertRaises(ValueError):
                reader.decode(invalid)
        for bad in ("1/0", "1e99999", "1e4097", "1_000", " 1", True):
            with self.assertRaises(ValueError):
                reader.coordinate(bad)
        for good in ("-3/4", ".125", "+0.5", "1e-42", 17):
            self.assertEqual(reader.coordinate(good), Q(good))
        p = endpoints(3, 2, 5, 1)
        proof = solver.Search(p, 8).run(8)
        for key in proof:
            smaller = {k: v for k, v in proof.items() if k != key}
            with self.assertRaises(ValueError):
                reader.verify(p, smaller)
        for change in [
            {"complete": True},
            {"exact_choice": True},
            {"interval": 1},
            {"chosen": [True] * 4},
            {"bits": 7},
            {"bits": 4097},
            {"input": p | {"degrees": [2, 2, 2]}},
        ]:
            with self.assertRaises(ValueError):
                reader.verify(p, proof | change)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--extended", action="store_true")
    options = parser.parse_args()
    load(options.source)
    extended = options.extended
    unittest.main(argv=[sys.argv[0]], verbosity=2)
