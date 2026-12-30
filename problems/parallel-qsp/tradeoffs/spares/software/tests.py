"""Regression checks independent of the stored optimum summaries."""

from fractions import Fraction as Q
from pathlib import Path
import json
import copy

import first
import solve
import threshold
import verify

BASE = Path(__file__).resolve().parent.parent / "cases"
REJECTIONS = 0


def fail_test(fn, *args):
    global REJECTIONS
    try:
        fn(*args)
    except ValueError:
        REJECTIONS += 1
        return
    raise ValueError("invalid case accepted")


def checks():
    k, s, d = 2, 1, Q(1, 20)
    doc = verify.read(BASE / "k2-s1-1-20.json")
    lo, hi, _ = verify.verify(doc, k, s, d)
    verify.need(lo == hi == Q(29, 4), "cubic analytic comparison")
    for key, value in (("version", "edit"), ("k", 1), ("s", True),
                       ("extra", 0), ("error", "1/10"), ("error", "2/40"),
                       ("coefficients", [1]), ("dual", None)):
        fail_test(verify.verify, {**doc, key: value}, k, s, d)
    for value in (0, 0.0, "0/1", "0/0", "1", "1/30", False):
        bad = copy.deepcopy(doc)
        bad["coefficients"][0] = value
        fail_test(verify.verify, bad, k, s, d)
    for nodes in ([[1, "0"]], [["0", "2"]], [["0", "0"]], [["-1", "1"]],
                  [["3/2", "1"]], [["0", "1"], ["0", "-1"]], [["1/2", "01"]]):
        fail_test(verify.verify, {**doc, "dual": nodes}, k, s, d)
    fail_test(verify.verify, {**doc, "dual": []}, k, s, d, Q(1, 100))
    fail_test(verify.verify, doc, k, s, d, None, [0, 1, 1])
    fail_test(verify.verify, doc, k, s, d, -1)
    fail_test(verify.fields, [("k", 1), ("k", 2)])
    fail_test(verify.check_interval, [Q(0), Q(4), Q(-4)], Q(1, 4))
    for value in (True, 0.125, "-1/3", "1e-1", "91/0", "4/3"):
        fail_test(solve.solve, 2, 1, value)
    fail_test(solve.solve, 3, -1, d)
    fail_test(solve.solve, True, 1, d)
    fail_test(solve.solve, 2, 1, d, 17, 2, [0, 0.3, 1])
    fail_test(first.exact, 2, 1, Q(1, 10))
    fail_test(threshold.level, True, Q(1, 4))
    print("Invalid requests, reports and pointwise shortcuts rejected", REJECTIONS)


def structural():
    m = 0
    for k in range(1, 33):
        verify.need(solve.chebyshev(k, 0) == verify.target(k), "two coefficient formulas")
        for j in range(13):
            x = Q(j, 12)
            v = sum(c * x**i for i, c in enumerate(verify.target(k)))
            verify.need(v == verify.value(k, x), "value recurrence")
            m += 1
    print("Exact recurrence evaluations", m)
    verify.need(first.first(2, 1)[:2] == (Q(1, 12), 2), "finite breakpoint")
    test = 0
    for k in range(1, 73):
        for s in range(1, 5):
            d, p, x, y = first.first(k, s)
            # Check the successive-width quotient in the proof directly.
            rho = Q(1)
            for n in range(k, k+s):
                rho *= Q(n*(n+1-p), (n+1)*(n+p))
            verify.need(2*d == rho and 2*y[p]*d == x[p], "finite formula")
            test += 1
    print("Integer median thresholds", test)
    for key, err in (("0-1", Q(0)), ("1-20", Q(1, 20)), ("1-12", Q(1, 12))):
        obj = verify.read(BASE / ("k2-s1-" + key + ".json"))
        a, b, _ = verify.verify(obj, 2, 1, err)
        verify.need(a <= first.exact(2, 1, err) <= b, "first interval")
    for s in range(6):
        last = Q(-1)
        for j in range(s + 2):
            x, y = threshold.bracket(s, j, 42)
            verify.need(last < x <= y and y-x <= Q(1, 1 << 42), "threshold ordering")
            if j not in (0, s+1):
                verify.need(threshold.level(s, x) == j-1 and threshold.level(s, y) == j,
                            "threshold straddle")
            last = y
    print("Asymptotic threshold ordering and bisection verified through five spare slots")


def custom():
    for k, s, d, c in (
        (2, 1, Q(0), [1, -2, 1]),
        (2, 0, Q(1, 8), [0, Q(-1, 3), Q(1, 6)]),
        (1, 1, Q(1, 8), [Q(1, 7), Q(-1, 7)]),
        (3, 0, Q(3, 4), [1, 1, 1, 1]),
        (2, 2, Q(1), [0, Q(1, 2), Q(-1, 7)]),
    ):
        obj, bounds, _ = solve.solve(k, s, d, other=c)
        pair = verify.verify(json.loads(json.dumps(obj)), k, s, d, Q(1, 1 << 18), c)
        verify.need(bounds == pair, "custom example")
    print("Five rational inputs solved and checked")


if __name__ == "__main__":
    structural()
    checks()
    custom()
