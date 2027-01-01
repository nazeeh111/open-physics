"""Certify the exact transfer of the cubic family in the paper.

Example:
    python3 -BSO software/cubic.py 4096
    python3 -BSO software/cubic.py 4096 --check cases/cubic4096.json
    python3 -BSO software/cubic.py --test

The input h is an integer multiple of four at least 4096. The output
contains exact multiplicities, allocation, a continuous initial cost
enclosure and a certificate of simultaneous endpoint maxima.
"""

import argparse
import json
from copy import deepcopy
from fractions import Fraction as F
from pathlib import Path

from witness import log_bounds, require, series, unambiguous

POWER = 60
SCALE = 2**POWER


def log_half_index(h):
    """Enclose log h by positive series before taking the integer part."""
    require(
        type(h) is int and h >= 4096 and h % 4 == 0,
        "h must be a multiple of four at least 4096",
    )
    terms = 26
    while True:
        lo, hi = log_bounds(F(h), terms)
        j = lo // 2
        if hi < 2 * j + 2:
            return j
        terms *= 2


def ordinary(h, j):
    return 2 * h**4 + 4 * h**3, h**4, h**4 + 4 * h**3 + h * j


def counts(h, j, step):
    a, b, c = ordinary(h, j)
    n = step * h * j // 4
    return [
        [a // 2 - n, b // 2, c // 2 + n, 1, 0],
        [a // 2 + n, b // 2, c // 2 - n, 0, 1],
    ]


def prove_peak_bounds(h, j):
    """Check a continuous upper bound for each Taylor remainder and derivative."""
    require(F(j, h) <= F(1, 512) and F(j**2, h - 1) < F(1, 100), "cutoff assumptions")
    a, b, c = ordinary(h, j)
    require(a + c <= 4 * h**4 and b == h**4, "ordinary counts")

    # |1+2i| is less than 9/4, a rational majorant for the fifth-order tail.
    def tail(u):
        return u**5 * (4 - 3 * u) / (1 - u) ** 2

    for step in (0, 1):
        marked, free = counts(h, j, step)
        require(sum(marked) == sum(free) and min(marked + free) >= 0, "slot counts")
        require([x + y for x, y in zip(marked, free)] == [a, b, c, 1, 1], "identity")
        for slot, sgn in ((marked, -1), (free, 1)):
            aa, bb, cc, _, imag = slot
            reals = (1, -3, -11, -7)
            coeffs = [
                F(aa * (-1) ** (k + 1) - bb * reals[k - 1] - cc, k * h**k)
                for k in range(1, 5)
            ]
            require(coeffs[0] == -F((1 - sgn * step) * j, 2), "linear term")
            residual = (coeffs[1] + 2 * h, coeffs[2] - 2 * h, coeffs[3] - F(1, 2))
            expected = (
                -F(j, 4 * h),
                -F((1 - sgn * step) * j, 6 * h**2),
                -F(1, h) - F(j, 8 * h**3),
            )
            require(residual == expected, "Taylor coefficients")
            bound = sum(k * (k - 1) * abs(v) for k, v in enumerate(residual, 2))
            bound += (
                (aa + cc) * tail(F(1, h)) + bb * tail(F(9, 4 * h)) + F(2 * imag, h * h)
            )
            require(bound <= F(150 + j, h) < F(1, 8), "Taylor tail")
    require(F(3 * h, 8) - j > 1 and j >= 4, "outer derivative")
    # e>5/2, so sqrt(2h/(e(h−1))) < 1. The remaining
    # exponential error 1/100+1/8 is strictly below 3/8.
    require(2 * h * 2 < 5 * (h - 1) and F(1, 100) + F(1, 8) < F(3, 8), "marked peak")


def derivative(x, h, free):
    """Exact derivative of the initial unmarked log."""
    a, b, c, _, _ = free
    q = h * h - 2 * h * x + 5 * x * x
    return a / (h + x) + b * (5 * x - h) / q - c / (h - x) + x / (h * h + x * x)


def log1p(v, terms):
    """Use log(1+v) = 2 atanh(v/(2+v)) with signed outward bounds."""
    lo, hi = series(abs(v / (2 + v)), terms)
    return (2 * lo, 2 * hi) if v >= 0 else (-2 * hi, -2 * lo)


def log_interval(x, h, free):
    a, b, c, _, _ = free
    t = x / h
    terms = 10
    terms_in_sum = ((a, t), (F(b, 2), -2 * t + 5 * t * t), (c, -t), (F(1, 2), t * t))
    bounds = [tuple(v * y for y in log1p(w, terms)) for v, w in terms_in_sum]
    return tuple(sum(row) for row in zip(*bounds))


def bracket(h, free):
    # Concavity on [-1,0] and the two derivative signs were proved
    # analytically. Also check the signs over the actual fractions.
    lo, hi = F(-1), F(0)
    require(derivative(lo, h, free) > 0 > derivative(hi, h, free), "critical interval")
    steps = POWER + h.bit_length()
    for _ in range(steps):
        mid = (lo + hi) / 2
        if derivative(mid, h, free) > 0:
            lo = mid
        else:
            hi = mid
    tangent = derivative(lo, h, free) * (hi - lo)
    low, high = log_interval(lo, h, free)
    endlo, endhi = log_interval(F(1), h, free)
    lower = low - endhi
    upper = high + tangent - endlo
    aa = lower * SCALE
    bb = upper * SCALE
    limits = [aa // 1, -((-bb) // 1)]
    require(0 < limits[0] < limits[1] <= limits[0] + 2, "insufficient precision")
    return {
        "power_of_two": steps,
        "numerators": [int(lo * 2**steps), int(hi * 2**steps)],
    }, limits


def build(h):
    j = log_half_index(h)
    prove_peak_bounds(h, j)
    start = counts(h, j, 0)
    point, logs = bracket(h, start[1])
    return {
        "h": h,
        "j": j,
        "root_order": ["-h", "h/(1+2i)", "h", "0", "ih"],
        "degree_per_factor": sum(start[0]),
        "initial_counts": start,
        "initial_peak": point,
        "initial_log_cost": {"power_of_two": POWER, "numerators": logs},
        "exchanged_pairs": h * j // 4,
        "optimal_counts": counts(h, j, 1),
        "optimal_cost": 1,
    }


def verify(h, data):
    expected = build(h)
    require(
        json.dumps(data, sort_keys=True) == json.dumps(expected, sort_keys=True),
        "invalid coefficient, degree, calibration or enclosure",
    )


def cancellation_regression():
    # 2 cos(pi j/6) = a + b sqrt(3) for pairs (a,b).
    cs = (
        (2, 0),
        (0, 1),
        (1, 0),
        (0, 0),
        (-1, 0),
        (0, -1),
        (-2, 0),
        (0, -1),
        (-1, 0),
        (0, 0),
        (1, 0),
        (0, 1),
    )
    for k in (20, 40, 80, 160):
        r = 6 * 2**k
        lam = r**3
        j = log_half_index(lam)
        u = lam * r**3 // 2
        v = (lam + j) * r * r // 3
        n = [
            2 * u - u * cs[3 * t % 12][0] // 2 + v * cs[2 * t % 12][0] // 2
            for t in range(12)
        ]
        total = sum(n)
        require(total == 12 * r**6 and all(x > 0 and x % 2 == 0 for x in n), "counts")
        for power in range(1, 13):
            moment = tuple(
                sum(x * cs[t * power % 12][i] for t, x in enumerate(n)) for i in (0, 1)
            )
            target = {2: 6 * v, 3: -6 * u, 9: -6 * u, 10: 6 * v, 12: total}.get(
                power, 0
            )
            require(moment == (2 * target, 0), "trigonometric moment")
        tail = F(total, 9) * F(10, r) ** 9 / (1 - F(10, r))
        q4 = F(total, r**4)
        s = F(total, 2 * r * r) + lam + j
        require(
            tail < F(1, 1000) and q4 == 12 * r * r and q4 <= s / 24,
            "cancellation bounds",
        )
    require(
        (1 - F(30, 144) ** 2) - (F(1, 4) + F(1, 6)) > 0
        and (1 - F(30, 144) ** 2 - F(1, 4) - F(1, 6)) ** 2 > F(1, 6),
        "centered comparison",
    )


def tests():
    for h in (4096, 4100, 8192, 65536, 2**20, 2**32, 2**100, 2**256):
        data = build(h)
        verify(h, data)
        print(
            "h",
            h,
            "j",
            data["j"],
            "moved",
            data["exchanged_pairs"],
            "log cost x 2^60",
            *data["initial_log_cost"]["numerators"],
        )
    case = Path(__file__).resolve().parents[1] / "cases/cubic4096.json"
    data = json.loads(case.read_text(encoding="utf-8"), object_pairs_hook=unambiguous)
    verify(4096, data)
    changes = (
        ("initial_log_cost", None),
        ("degree_per_factor", 3),
        ("h", 4100),
        ("optimal_cost", True),
        ("exchanged_pairs", 0),
        ("optimal_counts", data["initial_counts"]),
        ("initial_peak", 0),
        ("root_order", list(reversed(data["root_order"]))),
    )
    for field, changed in changes:
        bad = deepcopy(data)
        bad[field] = changed
        try:
            verify(4096, bad)
        except ValueError:
            continue
        raise ArithmeticError("modified record accepted")
    cancellation_regression()
    print(
        "8 transfer sizes, stored certificate, 8 rejections and 48 exact moments passed."
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("h", nargs="?", type=int)
    parser.add_argument("--check", type=Path)
    parser.add_argument("--test", action="store_true")
    args = parser.parse_args()
    try:
        if args.test:
            require(args.h is None and not args.check, "use --test alone")
            tests()
        elif args.check:
            data = json.loads(
                args.check.read_text(encoding="utf-8"), object_pairs_hook=unambiguous
            )
            verify(args.h, data)
            print("Verified the two allocations, critical point bracket and costs.")
        else:
            print(json.dumps(build(args.h), indent=2, sort_keys=True))
    except (ValueError, KeyError, TypeError, OSError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
