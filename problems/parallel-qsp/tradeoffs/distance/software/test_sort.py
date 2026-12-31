#!/usr/bin/env python3
"""Deterministic checks of the ordinary family. Run with python3 -B.

Small labeled allocations are enumerated. Exact Bernstein coefficients
bound the slot products throughout the interval independently of the
ordinary/marker argument. The large examples stay compressed.
"""
from copy import deepcopy
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, prod
from pathlib import Path
import subprocess
import sys

import check_sort as checker
import sort as solver

CASES = Path(__file__).resolve().parents[1] / "cases" / "ordinary"


def need(condition, reason):
    if not condition:
        raise AssertionError(reason)


def calibrated(u, v, count=1):
    """The squared endpoint gain equals ((1+u)/(1-u))**2."""
    return [str((1+v)*u), str(v*(1-(1+v)*u*u)), count]


def examples():
    distinct = [["-201/200", "1/25600", 1], ["-199/200", "1/32400", 1]]
    for j in (9, 2, 4, 7, 1, 6, 3, 10, 8, 5):
        distinct.append(calibrated(F(j, 50+j), F(j, 11)))
    prescribed = [[1, "1/10000", 2], [0, "1/2", 1], ["-1/20", "1/4", 3],
                  ["-1/10", "1/3", 4], ["-1/8", "1/4", 3]]
    threshold = [[-1, "1/10000", 2], ["1/8", 0, 11]]
    q = 10**18
    h = F(1, 100*q)
    huge = [[-1, str(h*h), 1], [str(h-1), str(4*h*h), 1],
            calibrated(F(10, q), F(3, 4), 2*q-2), calibrated(F(6, q), F(1, 4), q),
            calibrated(F(8, q), F(1, 2), q)]
    return {
        "distinct": {"roots": distinct, "caps": [3]*4},
        "prescribed": {"roots": prescribed, "degrees": [1, 5, 3, 4], "reflect": True},
        "threshold-low": {"roots": threshold, "caps": [6]*3},
        "threshold-high": {"roots": threshold, "caps": [7]*3},
        "compressed": {"roots": huge, "caps": [q]*4}
    }


def exact_cost(answer):
    return prod(F(v)**m for v, m in answer["K_squared"])


def run(instance):
    answer = solver.solve(instance)
    checker.verify(instance, answer)
    return answer


def replay():
    for name, data in examples().items():
        path = CASES / (name + ".json")
        key = CASES / "answers" / path.name
        need(checker.load(path) == data, "example data changed")
        answer = run(solver.read_input(path))
        need(answer == checker.load(key), "example certificate changed")
        if name == "distinct":
            need(all(len({F(row[j]) for row in data["roots"]}) == 12 for j in (0, 1)),
                 "distinct data collision")
            need(exact_cost(answer) == prod(F(25+j, 25)**2 for j in range(1, 7)), name)
        elif name == "prescribed":
            need(exact_cost(answer) == F(541, 461)**3, name)
        elif name == "compressed":
            q = 10**18
            expected = [[str(F(q+j, q-j)**2), q] for j in (6, 8)]
            need(answer["K_squared"] == expected, name)
        else:
            need(exact_cost(answer) == (1 if name == "threshold-high" else F(81, 49)), name)
        print(name, solver.summary(answer))


def bernstein_nonnegative(coeffs, depth=0):
    if min(coeffs) >= 0:
        return
    need(depth < 16, "Bernstein certificate failed")
    # Subdivide in half by the de Casteljau recursion.
    left, right = [coeffs[0]], [coeffs[-1]]
    while len(coeffs) > 1:
        coeffs = [(a+b)/2 for a, b in zip(coeffs, coeffs[1:])]
        left.append(coeffs[0])
        right.append(coeffs[-1])
    bernstein_nonnegative(left, depth + 1)
    bernstein_nonnegative(right[::-1], depth + 1)


def exhaustive(data):
    factors = []
    for a, h, m in data["roots"]:
        a = F(a) * (-1 if data.get("reflect") else 1)
        h = F(h)
        den = (1-a)**2+h
        # Squared modulus after x=2t-1, normalized at t=1.
        poly = (((1+a)**2+h)/den, -4*(1+a)/den, 4/den)
        factors.extend([poly]*m)
    limits = data.get("caps", data.get("degrees"))
    slots = len(limits)
    need(len(factors) <= 13, "only small cases may be expanded")

    @lru_cache(maxsize=None)
    def squared_norm(indices):
        coeffs = [F(1)]
        for j in indices:
            expanded = [F(0)] * (len(coeffs)+2)
            for i, c in enumerate(coeffs):
                for k, w in enumerate(factors[j]):
                    expanded[i+k] += c*w
            coeffs = expanded
        bound = max(coeffs[0], sum(coeffs))
        # The larger endpoint value is a lower bound. Certify the reverse
        # on [0,1] by the Bernstein coefficients of bound - polynomial.
        degree = len(coeffs)-1
        terms = [c / comb(degree, j) for j, c in enumerate(coeffs)]
        cert = [bound - sum(terms[j]*comb(i, j) for j in range(i+1))
                for i in range(degree+1)]
        bernstein_nonnegative(cert)
        return bound

    count = 0
    best = None

    def visit(i, available, cost):
        nonlocal count, best
        if i == slots-1:
            need(len(available) <= limits[i], "last slot overflow")
            current = cost * squared_norm(available)
            count += 1
            if best is None or current < best:
                best = current
            return
        lo = max(0, len(available)-sum(limits[i+1:]))
        hi = min(len(available), limits[i])
        for size in range(lo, hi+1):
            for chosen in combinations(available, size):
                other = tuple(x for x in available if x not in chosen)
                visit(i+1, other, cost*squared_norm(chosen))

    visit(0, tuple(range(len(factors))), F(1))
    need(count > 0 and best == exact_cost(run(data)), "exhaustive minimum disagrees")
    subsets = squared_norm.cache_info().currsize
    need(squared_norm(tuple(range(len(factors)))) == 1, "full product norm")
    return count, subsets


def small():
    cases = examples()
    tests = [cases["distinct"], cases["prescribed"]]
    for n, limits in ((6, [2, 2, 2]), (6, [1, 2, 1, 3]), (6, [7, 7]),
                      (7, [0, 4, 3]), (7, [2, 3, 4]), (8, [2, 2, 2, 2])):
        tests.append({"roots": [[-1, 0, 1], [0, 0, 1], ["1/4", 1, 1],
                                ["1/10", "1/4", n-3]], "caps": limits})
    # Two markers with unequal capacities and a spare slot of size zero.
    tests.append({"roots": cases["distinct"]["roots"], "caps": [6, 0, 5, 2]})
    total = certified = 0
    for data in tests:
        count, checked = exhaustive(data)
        total += count
        certified += checked
    print("continuous exhaustive cases", len(tests), "labeled assignments", total,
          "slot subsets", certified, "full norms", len(tests))


def large():
    r, n = 16, 4096
    m = n-r
    rows = []
    for j in range(1, r+1):
        step = F(j, 2**20)
        rows.append([str(step-1), str(step*step), 1])
    expected = []
    for j in range(1, m+1):
        u = F(m+j, 200*m)
        rows.append(calibrated(u, F(j, m+1)))
        if j <= n//2:
            expected.append([str(((1+u)/(1-u))**2), 1])
    need(len({F(row[0]) for row in rows}) == n, "projection collision")
    need(len({F(row[1]) for row in rows}) == n, "height collision")
    shuffled = [rows[(1237*j) % n] for j in range(n)]
    answer = run({"roots": shuffled, "caps": [128]*32})
    need(answer["K_squared"] == expected, "large calibrated cost")
    print("distinct stress", solver.summary(answer))


def rejects(callback, label):
    try:
        callback()
    except ValueError:
        return
    raise AssertionError("accepted " + label)


def challenge():
    cases = examples()
    # The unit gain and exact half-integer logarithm cases.
    for x, h, expected in ((0, 1, F(1)), ("1/4", "7/16", F(8))):
        data = {"roots": [[-1, 0, 1], [x, h, 5]], "caps": [3, 3]}
        need(exact_cost(run(data)) == expected, "special cost")
    # Fewer slots than markers, all prescribed degrees at ceil(n/r).
    need(run({"roots": [[-1, 0, 8], ["1/8", 0, 41]], "degrees": [7]*7})
         ["paid_count"] == 0, "excess markers")
    # A boundary marker and a tie between different ordinary heights.
    tie = [[-1, "1/2304", 1], calibrated(F(1, 8), F(1, 3), 2),
           calibrated(F(1, 8), F(1, 2), 3)]
    need(run({"roots": tie, "caps": [3, 3]})["K_squared"] == [["81/49", 3]],
         "boundary and gain tie")

    # Bracket 6**(1/5) with consecutive rational gains 10**(-300) apart.
    den = 10**300
    low, high = den, 2*den
    target = 6*den**5
    while high-low > 1:
        mid = (low+high)//2
        if mid**5 < target:
            low = mid
        else:
            high = mid
    need(low**5 < target < high**5, "gain bracket")
    def boundary(j):
        return {"roots": [[-1, 0, 1], [str(F(j-den, j+den)), 0, 5]], "caps": [3, 3]}
    good = run(boundary(low))
    checker.verify(boundary(low), good)

    data = cases["distinct"]
    answer = run(data)
    wrong = [boundary(high), {**data, "reflect": 1}, {**data, "junk": 1},
             {**data, "degrees": [6, 6]}, {**data, "degrees": None},
             {**data, "caps": [8, 4]}, {**data, "caps": [3, 3]},
             {**data, "caps": [True, 6, 5]}, {**data, "caps": [6, 6, -1]},
             {"roots": data["roots"], "degrees": [7, 5]},
             {"roots": data["roots"], "degrees": [5, 5, 5]}]
    for row in ([-1, "1/2000", 1], [-1, 0, True], [0.125, 0, 1],
                ["1/0", 0, 1], [0, -1, 1], ["3/4", 0, 1], [0, 2, 1],
                [0, 0, 0], ["--1", 0, 1]):
        bad = deepcopy(data)
        bad["roots"][0] = row
        wrong.append(bad)
    huge = deepcopy(cases["compressed"])
    huge["roots"][2] = calibrated(F(11, 10**18), F(3, 4), 2*10**18-2)
    wrong.append(huge)
    for i, bad in enumerate(wrong):
        rejects(lambda: solver.solve(bad), f"bad input {i}")
        rejects(lambda: checker.verify(bad, answer), f"bad input in checker {i}")

    false = []
    for key, value in (("schema", "ordinary-v2"), ("n", 13), ("anchor", True),
                       ("markers", 0), ("paid_count", 3), ("slots", []),
                       ("K_squared", []), ("extra", 0)):
        false.append({**answer, key: value})
    for key, value in (("lower", -1), ("bits", 39), ("upper", 10**50)):
        bad = deepcopy(answer)
        bad["log2_K"][key] = value
        false.append(bad)
    bad = deepcopy(answer)
    bad["log2_K"]["lower"] += 10
    bad["log2_K"]["upper"] += 10
    false.append(bad)
    for pair in ([0, 2], [0, True], [0, 0], [-1, 1], [1, 1], [False, 1]):
        bad = deepcopy(answer)
        bad["slots"][0][0] = pair
        false.append(bad)
    for term in (["1", 1], [answer["K_squared"][0][0], True]):
        bad = deepcopy(answer)
        bad["K_squared"][0] = term
        false.append(bad)
    # Preserve all row counts and degree limits while moving a larger
    # ordinary gain out of a marked slot and replacing it with a smaller one.
    bad = deepcopy(answer)
    left, right = bad["slots"][0], bad["slots"][2]
    left[-1], right[0] = right[0], left[-1]
    left.sort()
    right.sort()
    false.append(bad)
    for i, bad in enumerate(false):
        rejects(lambda: checker.verify(data, bad), f"forged certificate {i}")
    print("special and boundary cases passed, invalid inputs", len(wrong),
          "forged certificates", len(false))


def log_checks():
    # At modest precision, exponentiation checks both log implementations
    # without evaluating any transcendental function.
    tests = 0
    for p in (4, 7, 10, 12):
        for d in (1, 3, 17, 257):
            for num in (d, d+1, 2*d-1, 2*d, 2*d+1, 5*d+3, 17*d-1):
                x = F(num, d)
                top, bottom = x.numerator**(1 << p), x.denominator**(1 << p)
                for enclosure in (solver.log2_bounds, checker.logarithm):
                    lo, hi = enclosure(x, p)
                    need((bottom << lo) <= top <= (bottom << hi), "outward log error")
                    tests += 1
    print("exact comparisons for log enclosures", tests)


def command_line():
    tool = Path(__file__).resolve().parent
    inp = CASES / "distinct.json"
    make = [sys.executable, "-B", str(tool/"sort.py")]
    check = [sys.executable, "-B", str(tool/"check_sort.py")]
    output = subprocess.run(make + [str(inp)], capture_output=True, check=True).stdout
    result = subprocess.run(check + [str(inp), "-"], input=output, capture_output=True)
    need(result.returncode == 0, "certificate CLI")
    duplicate = b'{"n": 12, ' + output.lstrip()[1:]
    need(subprocess.run(check + [str(inp), "-"], input=duplicate,
                        capture_output=True).returncode == 2, "repeated certificate field")
    duplicate = b'{"caps": [3,3,3,3], ' + inp.read_bytes().lstrip()[1:]
    need(subprocess.run(make + ["-"], input=duplicate, capture_output=True).returncode == 2,
         "repeated instance field")
    print("CLI pipeline and duplicate-key rejections passed")


if __name__ == "__main__":
    replay()
    small()
    large()
    challenge()
    log_checks()
    command_line()
