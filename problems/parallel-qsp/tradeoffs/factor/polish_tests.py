"""Exact checks of the compressed proposals and their separate proof reader.

Standard library only. The norm comparison for the small optimality study
uses exact rational endpoint products independently of both norm oracles.
"""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from math import prod
from pathlib import Path
from random import Random

import factor  # Registers the sibling solvers before their imports.

# isort: split
from check import insist
from peak import Peak

import tests
from chord import Chord
from polish_cases import cases, mixed
from polish_check import FORMAT, indices, total, verify
from polish_search import Scores, assignment, line, solve
from row_model import Model, initial, pack

PARAMS = (F(1, 40), F(1, 20), F(0))


def endpoint_value(z, counts):
    """If |a| <= 1/3 each squared distance is below the weighted
    harmonic mean of its values at -1 and 1 with weights (1-x,x+1)/2.
    Indeed the cleared difference has sign (1-x^2)(1+h-3a^2+2ax).
    Apply harmonic <= geometric and multiply. The maximum is an endpoint.
    """
    insist(all(abs(x) <= F(1, 3) for x, h in z), "outside test strip")
    return max(
        prod(((e - x) ** 2 + h) ** m for (x, h), m in zip(z, counts, strict=True))
        for e in (-1, 1)
    )


def exact_study():
    rng = Random(19043)
    winners = Counter()
    comparisons = 0
    worst = F(1)
    for case in range(60):
        k, q = [(2, 4), (3, 3), (4, 2)][case % 3]
        n = k * q
        data = {
            "k": k,
            "q": q,
            "quadratics": [
                [str(F(a, 60)), str(F(rng.randrange(8), 70) if j % 2 else F(0)), 1]
                for j, a in enumerate(rng.sample(range(-20, 21), n))
            ],
        }
        pool = factor.inventory(data)
        m = Model(data, pool, 32)
        incumbent = solve(data, pool, 32)
        checked = verify(data, pool, incumbent, 32, PARAMS)
        chosen = m.check(incumbent["slots"])
        base = initial(m)
        prices = {}
        for ids in combinations(range(n), q):
            row = tuple(int(i in ids) for i in range(n))
            prices[ids] = endpoint_value(m.z, row)

        def partitions(ids, q=q, prices=prices):
            # Pin the first unassigned root in the next row to remove
            # row permutations. This still visits every unlabeled partition.
            if len(ids) == q:
                yield prices[ids]
                return
            for extra in combinations(ids[1:], q - 1):
                left = (ids[0],) + extra
                rem = tuple(i for i in ids if i not in left)
                for price in partitions(rem):
                    yield prices[left] * price

        all_prices = list(partitions(tuple(range(n))))
        comparisons += len(all_prices)
        optimum = min(all_prices)

        def value(plan, m=m):
            return prod(endpoint_value(m.z, row) ** t for row, t in plan.items())

        a, b = value(chosen), value(base)
        insist(optimum <= a <= b, "polish worsened a cyclic result")
        if checked["exact_choice"]:
            insist(a == optimum, "spurious exactness")
            winners["proved_optimal"] += 1
        if a == optimum:
            winners["polish_optimal"] += 1
        if b == optimum:
            winners["cyclic_optimal"] += 1
        if a < b:
            winners["strict_improvements"] += 1
        true_sq = a / endpoint_value(m.z, m.m)
        low, high = map(F, checked["chosen"]["K2"])
        insist(low <= true_sq <= high, "normalized squared cost missing")
        worst = max(worst, a / optimum)
    print("exact endpoint study, 60 instances,", comparisons, "unlabeled partitions")
    print("optimality counts", sorted(winners.items()), "largest K2/optimum", float(worst))


def chord_comparisons():
    rng = Random(19044)
    tests_run = exact_ends = 0
    for case in range(90):
        z = [
            (F(a, 18), F(0) if rng.randrange(3) else F(rng.randrange(1, 20), 80))
            for a in rng.sample(range(-24, 25), rng.randrange(1, 10))
        ]
        if case % 10 == 0:
            z = [(-1, 0), (1, 0), (0, F(1, 10 ** (case + 8)))]
        if case == 39:
            z = [(F(-1, 10**40), 0), (0, 0), (F(1, 10**40), 0)]
        counts = tuple(rng.randrange(7) for _ in z)
        if case == 39:
            counts = (4, 10**31, 4)
        bits = [8, 19, 48, 81][case % 4]
        larger = Peak(z, bits + 12, squared=True)
        fast = Chord(z, max(1, sum(counts)), bits)
        v = fast.row(counts)
        w = fast.row(counts, witness=v.at)
        a, b, _ = larger.row(counts)
        insist(
            v[:3] == w[:3] and max(v.lo << 12, a) <= min(v.hi << 12, b),
            "continuous oracles disagree",
        )
        if w.end is not None:
            exact_ends += 1
            values = [((w.end - x) ** 2 + h, m) for (x, h), m in zip(z, counts) if m]
            insist(all(s > 0 for s, _ in values), "zero maximizer")
            # Integer log bounds at the announced endpoint. This uses
            # a separate check at greater precision than the certificate.
            from peak import _half_log

            tick = bits + 12 + sum(counts).bit_length() + 8
            score = sum(c * _half_log(t.numerator, t.denominator, tick) for t, c in values)
            insist(
                score <= b << (tick - bits - 12)
                and score + 2 * sum(counts) >= a << (tick - bits - 12),
                "bad endpoint claim",
            )
        tests_run += 1
    print("continuous oracle comparisons", tests_run, "including", exact_ends, "endpoint checks")


def local_search_tests():
    rng = Random(19045)
    for k in range(1, 7):
        for _ in range(16):
            costs = [[rng.randrange(-12, 13) for _ in range(k)] for _ in range(k)]
            p = assignment(costs)
            insist(sorted(p) == list(range(k)), "non-permutation")

            def value(perm, costs=costs):
                return sum(row[i] for row, i in zip(costs, perm))

            insist(value(p) == min(map(value, permutations(range(k)))), "assignment error")
    for _ in range(200):
        a, b, d = [[rng.randrange(-35, 36) for _ in range(7)] for _ in range(3)]
        cap = rng.randrange(1, 65)
        best, t = line(a, b, d, cap)
        prices = [
            max(x + j * y for x, y in zip(a, d)) + max(x - j * y for x, y in zip(b, d))
            for j in range(1, cap + 1)
        ]
        insist(best == prices[t - 1] == min(prices), "line minimum")
    target = 10**80 + 123
    insist(
        line([target, 0], [0, target], [-1, 0], target * 8) == (target, target),
        "compressed line minimum",
    )
    for k in (2, 5, 13, 27):
        data = mixed(19, k, 1)
        pool = factor.inventory(data)
        model = Model(data, pool, 32)
        oracle = Chord(model.z, sum(model.m), model.b)
        scores = Scores(model, oracle, [], 1)
        plan = scores.merge(list(range(model.s)))
        model.check(pack(plan))
        result = scores.improve(plan, 1)
        model.check(pack(result))
        insist(scores.value(result) <= scores.value(plan), "loss in local refinement")
    print("96 exact assignment checks, 201 line minima and four merge/refinement checks")


def forged_guard():
    data = {"k": 2, "q": 2, "sites": [["-1/3", 1], ["-1/5", 1], ["1/5", 1], ["1/3", 1]]}
    pool = factor.inventory(data)
    m = Model(data, pool, 40)
    cycle = initial(m)
    worse = Counter([(1, 1, 0, 0), (0, 0, 1, 1)])
    orbit = indices(m.m, cycle, worse)
    oracle = Chord(m.z, sum(m.m), m.b)
    norms = {u: oracle.row(u) for u in orbit}
    insist(total(worse, norms)[0] > total(cycle, norms)[1], "bad negative control")
    raw = {
        "format": FORMAT,
        "bits": 40,
        "stage": 2,
        "slots": pack(worse),
        "witnesses": [norms[u].at for u in orbit],
    }
    try:
        verify(data, pool, raw, 40, PARAMS)
    except ValueError as error:
        insist("no certified improvement" in str(error), "wrong guard failure")
    else:
        raise ArithmeticError("valid but inferior rows escaped guard")
    print("rejected a feasible inferior split with valid norm witnesses")


def protocol():
    path, out = tests.file(), tests.file()
    try:
        data = dict(cases())["five"]
        path.write_text(factor.encode(data))
        tests.call("solve", path, out, "--backend", "polish", "--steps", 0, rc=3)
        raw = factor.decode(out.read_bytes())
        insist(raw["certificate"]["stage"] == 0, "missing first checkpoint")
        for change, word in [
            (lambda q: q.update(stage=-1), "integer"),
            (lambda q: q.update(witnesses=[]), "witness count"),
            (lambda q: q["witnesses"].__setitem__(0, False), "noninteger"),
            (lambda q: q["witnesses"].__setitem__(0, 2**999), "invalid norm"),
            (lambda q: q["witnesses"].__setitem__(0, 0), "a zero"),
            (lambda q: q["slots"][0][1].__setitem__(0, 55), "inadmissible row"),
            (lambda q: q.update(bits=9), "proof precision"),
            (lambda q: q.update(optimal=True), "invalid polish proof"),
        ]:

            def mutate(doc, change=change):
                change(doc["certificate"])

            tests.reject(path, out, raw, mutate, word)
        check = tests.call("solve", path, out, "--resume", "--steps", 1, rc=3)
        insist(check["stage"] == 1, "lost stage")
        final = tests.call("solve", path, out, "--resume", "--probes")
        before = out.read_bytes()
        again = tests.call("verify", path, out, "--probes")
        insist(final | {"action": "Rechecked"} == again, "resume mismatch")
        tests.call("verify", path, out, "--exact", rc=4)
        tests.call("verify", path, out, "--search", rc=4)
        tests.call("verify", path, out, "--probes", human=True)
        tests.bad("solve", path, out, why="destination exists")
        tests.bad("solve", path, out, "--resume", "--backend", "cyclic", why="different backend")
        insist(out.read_bytes() == before, "changed completed record")
        doc = factor.decode(before)
        report = solve(data, factor.inventory(data), 48)
        insist(doc["certificate"] == report, "resumed plan differs")
        native = tests.file()
        try:
            native.write_text(factor.encode(report))
            tests.call("verify", path, native, "--native", "--backend", "polish")
        finally:
            native.unlink(missing_ok=True)
        for problem, message in [
            (dict(data, k=257), "at most 256"),
            ({"k": 2, "q": 1, "sites": [[0, 2]], "degrees": [1, 1]}, "prescribed degrees"),
            ({"k": 2, "q": 1, "coefficients": [1]}, "requires roots"),
        ]:
            path.write_text(factor.encode(problem))
            tests.bad("inspect", path, "--backend", "polish", why=message)
        print("CLI checkpoints, read-only verification, native proof and eight damaged records")
    finally:
        path.unlink(missing_ok=True)
        out.unlink(missing_ok=True)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--work", type=Path, help="directory for disposable CLI test files")
    tests.OUTPUT = ap.parse_args().work
    protocol()
    forged_guard()
    local_search_tests()
    chord_comparisons()
    exact_study()
    print("All polish checks passed.")
