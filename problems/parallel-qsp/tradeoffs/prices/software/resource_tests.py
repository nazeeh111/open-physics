"""Independent integer checks. Run python3 -BSO resource_tests.py [PROOF ...]."""

import json
import sys
from copy import deepcopy
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, prod
from pathlib import Path
from random import Random

import price_check
import resources as tool
from price_check import SCHEMA, read, verify


def check(ok, *detail):
    if not ok:
        raise ArithmeticError(*detail)


def reject(f, *args, **kw):
    try:
        f(*args, **kw)
    except (ValueError, ZeroDivisionError):
        return
    raise ArithmeticError("accepted invalid arguments", args, kw)


def split(text):
    m, sep, e = text.partition("e")
    return Q(m), int(e) if sep else 0


def ratio(num, den, power=1):
    a, i = split(num)
    b, j = split(den)
    # Subtract the exponents first. Never expand an astronomical number.
    check(abs(i - power * j) <= 1024)
    return a / b**power * Q(10) ** (i - power * j)


@lru_cache(maxsize=2048)
def log_bounds(q, bits):
    """Logarithms from directed integer square roots, independent of the tool."""
    unit = 1 << (2 * bits + 20)
    lo = q.numerator * unit // q.denominator
    hi = -(-q.numerator * unit // q.denominator)
    check(0 < lo <= hi)
    for _ in range(bits):
        lo = isqrt(lo * unit)
        hi = isqrt(hi * unit - 1) + 1
    # For y = q^(2^-bits), 1-1/y <= log(y) <= y-1.
    return Q((lo - unit) << bits, lo), Q((hi - unit) << bits, unit)


def log_decimal(text):
    q, exponent = split(text)
    t = 210 + abs(exponent).bit_length()
    a, b = log_bounds(q, t)
    l, h = log_bounds(Q(10), t)
    return a + min(exponent * l, exponent * h), b + max(exponent * l, exponent * h)


def enclose(interval, lower, upper):
    a, b = interval
    check(
        log_decimal(a)[1] <= lower <= upper <= log_decimal(b)[0],
        "missed exponential",
        interval,
        lower,
        upper,
    )


def check_counts(r):
    margin = Q(r["eta"]) - Q(r["tail"])
    risk = log_bounds(2 / Q(r["delta"]), 240)[1]
    exact = r["exact_norm_runs"]
    compiled = r["compiled"]
    check(ratio(exact, r["chosen"]["K4"][1]) * margin**2 >= 2 * risk)
    check(compiled["score"] == compiled["gain"][0])
    bias = Q(compiled["bias_upper"])
    check(0 <= 1 - ratio(*compiled["gain"]) <= bias <= 1)
    count = compiled["runs"]
    if count is None:
        check(margin <= bias)
    else:
        check(margin > bias)
        check(ratio(count, compiled["score"], 2) * (margin - bias) ** 2 >= 2 * risk)
    for value in (exact, count):
        if value is not None:
            mantissa, e = split(value)
            check(mantissa.denominator == 1 and mantissa > 0 and e >= 0)


def exercise(report, **options):
    before = deepcopy(report)
    r = tool.resources(report, **options)
    check(report == before and json.loads(json.dumps(r)) == r)
    check(r["degrees"] == report["degrees"])
    check(r["complete"] == report["complete"] and r["exact_choice"] == report["exact_choice"])
    check(r["query_depth_upper"] == 2 * max(r["degrees"]))
    norms, cost = report["log_norms"], report["log_K"]
    den = 1 << norms["denominator_power"]
    for target in ("chosen", "minimum"):
        a, b = cost[target]
        for name, j in (("K", 1), ("K2", 2), ("K4", 4)):
            enclose(r[target][name], Q(j * a, den), Q(j * b, den))
    lo, hi = norms["product"]
    enclose(r["product_norm"], Q(lo, den), Q(hi, den))
    for pair, (a, b), divisor in zip(
        r["factor_norms"], norms["factors"], r["compiled"]["divisors"], strict=True
    ):
        enclose(pair, Q(a, den), Q(b, den))
        check(pair[1] == divisor)
    h = sum(y for _, y in norms["factors"])
    enclose(r["compiled"]["gain"], Q(2 * max(0, h - hi), den), Q(2 * (h - lo), den))
    # Test the finite divisor model separately from the exact log model.
    factors = [split(divisor) for divisor in r["compiled"]["divisors"]]
    m, e = split(r["product_norm"][0])
    upper, u = split(r["compiled"]["gain"][1])
    shift = 2 * (sum(f for _, f in factors) - e) - u
    check(abs(shift) < 1024)
    check((prod(a for a, _ in factors) / m) ** 2 * Q(10) ** shift <= upper)
    check_counts(r)
    return r


def example(problem, head, kind="pending", bits=20):
    proof = {
        "schema": SCHEMA,
        "input": problem,
        "bits": bits,
        "interval": False,
        "chosen": head,
        "tree": [kind],
        "cuts": [],
    }
    return verify(problem, proof, exact=kind == "unit")


def exact_examples():
    # P=x(x^2-1), squared norm 4/27 and separate norms 2,1,2.
    data = {"k": 3, "q": 1, "sites": [[-1, 1], [0, 1], [1, 1]]}
    report = example(data, [1, 0, 0, 0, 1, 0])
    default = tool.resources(report)
    l, h = log_bounds(Q(40), 120)
    factor = 2 * 108**2 * 40**2
    check(137686687 < l * factor <= h * factor <= 137686688)
    check(default["exact_norm_runs"] == default["compiled"]["runs"] == "137686688")
    r = exercise(report, eta="0.04", delta="1/53", tail=Q(1, 100))
    check(not r["complete"] and r["theorem_3_2_degree_case"])
    for key, value in (("K2", 108), ("K4", 108**2)):
        a, b = map(Q, r["chosen"][key])
        check(a <= value <= b)
    c = r["compiled"]
    gain = prod(map(Q, c["divisors"])) ** 2 * Q(27, 4)
    check(Q(c["score"]) <= gain <= Q(c["gain"][1]))
    check(1 - Q(c["score"]) / gain <= Q(c["bias_upper"]))
    # Exact probabilities for diagonal two-level states. The successful
    # cyclic shift fixes just the constant label strings.
    for t in (Q(0), Q(1, 5), Q(1, 2), Q(49, 97), Q(1)):
        spectrum = (t, 1 - t)
        masses = [
            [x * ((x - a) / Q(divisor)) ** 2 for x in spectrum]
            for a, divisor in zip((-1, 0, 1), c["divisors"], strict=True)
        ]
        success = prod(map(sum, masses))
        fixed = sum(map(prod, zip(*masses, strict=True)))
        plus, minus = (success + fixed) / 2, (success - fixed) / 2
        check(0 <= minus <= plus <= success <= 1)
        target = Q(27, 4) * sum(x**5 * (x * x - 1) ** 2 for x in spectrum)
        check(target == fixed * gain)
        check(0 <= target - Q(c["score"]) * (plus - minus) <= Q(c["bias_upper"]))
        check((success == 0) == (t in (0, 1)))
    low = exercise(report, digits=2, eta="1/1000")
    check(low["compiled"]["runs"] is None)
    # Three identical complex sites counted as one input site of multiplicity 3.
    data = {"k": 3, "q": 1, "sites": [[0, -1, 3]]}
    symbolic = exercise(example(data, [1, 1], "unit"))
    check(symbolic["chosen"]["K"] == ["1", "1"])
    check(Q(symbolic["compiled"]["bias_upper"]) > 0)
    check(symbolic["exact_norm_runs"] == "11805")
    # Constant slots are still inputs to the cycle. Separate the two
    # ways to leave the balanced theorem's range.
    data = {"k": 4, "q": 1, "sites": [[0, 1]]}
    idle = exercise(example(data, [0, 0, 0], "unit"))
    check(not idle["theorem_3_2_degree_case"] and idle["slots"] == 4)
    data = {"k": 2, "q": 3, "degrees": [0, 3], "sites": [[-1, 3]]}
    wide = exercise(example(data, [0], "unit"))
    check(not wide["theorem_3_2_degree_case"] and wide["balanced_cap"] == 2)
    print("Verified a known three-slot K^2 of 108, symbolic unit costs and idle slots.")
    return report


def huge_examples():
    n = 10**128
    # Deliberately expensive feasible choice. K=4^n while the minimum is one.
    data = {"k": 2, "q": n, "sites": [[-1, n], [1, n]]}
    r = exercise(example(data, [n, 0]))
    check(r["minimum"]["K"][0] == "1" and not r["exact_choice"])
    a, b = log_bounds(Q(4), 650)
    for key, j in (("K", 1), ("K2", 2), ("K4", 4)):
        enclose(r["chosen"][key], j * n * a, j * n * b)
    check(split(r["compiled"]["runs"])[1] > n)
    check(len(json.dumps(r)) < 10000)
    # Product norms of enormous and tiny orders. Their normalized cost is one.
    positive = {"k": 3, "q": n, "sites": [[3, 1, 3 * n]]}
    negative = {"k": 2, "q": n, "sites": [["-3/4", n], ["3/4", n]]}
    for report, sign in (
        (example(positive, [n, n], "unit"), 1),
        (example(negative, [n // 2, n // 2], "unit"), -1),
    ):
        r = exercise(report)
        check(sign * split(r["product_norm"][0])[1] > 10**125)
        check(r["chosen"]["K4"] == ["1", "1"])
        check(r["exact_norm_runs"] == r["compiled"]["runs"] == "11805")
    # The intermediate product of mantissas has over 4300 decimal digits.
    many = {"k": 256, "q": 1, "sites": [[0, 1, 256]]}
    wide = exercise(example(many, [1] * 255, "unit"))
    check(wide["exact_norm_runs"] == wide["compiled"]["runs"] == "11805")
    print("Verified K = 4^(10^128), extreme cancellation, compact counts and 256 slots.")


def numerical_tests():
    rng = Random(12391)
    a = log_bounds(Q(10), 220)[0]
    t = (a.numerator << 144) // a.denominator
    pairs = [(0, 8), (1, 4096), (-1, 4096), (t, 144), (t + 1, 144)]
    for _ in range(40):
        pairs.append((rng.randint(-(1 << 150), 1 << 150), rng.randrange(181)))
    for n, b in pairs:
        for digits in (1, 8, 27):
            bounds = list(map(tool._show, tool._exp(n, b, digits)))
            enclose(bounds, Q(n, 1 << b), Q(n, 1 << b))
            check(1 <= ratio(bounds[1], bounds[0]) <= 1 + Q(4, 10 ** (digits - 1)))
    for delta in (Q(1, 2), Q(7, 8), Q(1, 20), Q(1, 10**40), Q(10**80 - 1, 10**80)):
        lo, hi = log_bounds(2 / delta, 360)
        check(hi <= tool._risk_log(delta, 24) <= lo + Q(1, 10**28))
    print("Verified directed exponentials near powers of ten and directed risk logs.")


def failure_tests(report):
    for kwargs in (
        {"delta": 0},
        {"delta": 1},
        {"eta": -1},
        {"tail": "1/40"},
        {"delta": "1/0"},
        {"eta": True},
        {"digits": 0},
        {"digits": False},
        {"tail": "-0.1"},
        {"eta": 0.04},
    ):
        reject(tool.resources, report, **kwargs)
    for key in ("denominator_power", "product", "factors"):
        bad = deepcopy(report)
        bad["log_norms"][key] = {"denominator_power": 0, "product": [5, 2], "factors": []}[key]
        reject(tool.resources, bad)
    print("Rejected inconsistent norm units, bad precision, invalid risks and errors.")


if __name__ == "__main__":
    if hasattr(price_check, "cli_limits"):
        price_check.cli_limits()
    numerical_tests()
    failure_tests(exact_examples())
    huge_examples()
    for path in sys.argv[1:]:
        proof = read(path)
        result = exercise(verify(proof["input"], proof))
        check(result["compiled"]["runs"] is not None)
        print(Path(path).name, result["chosen"]["K"], result["compiled"]["runs"])
