"""Alternative exact verification of the rational cubic family.

Compute the derivative of log squared modulus as a ratio of polynomials.
Isolate all real stationary points by Descartes' rule on rational subintervals.
For each candidate enclose the value independently by Taylor series of log(1+t).
"""

import argparse
import json
from fractions import Fraction as F
from itertools import pairwise
from math import comb
from pathlib import Path


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def multiply(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            c[i + j] += v * w
    return c


def evaluate(p, x):
    u = F()
    for a in reversed(p):
        u = u * x + a
    return u


def sign_variations(p, a, b):
    # Möbius interval transform w -> (a+b*w)/(1+w).
    d = len(p) - 1
    v = [F()] * (d + 1)
    for j, c in enumerate(p):
        if not c:
            continue
        row = multiply(
            [comb(j, k) * a ** (j - k) * b**k for k in range(j + 1)],
            [comb(d - j, k) for k in range(d - j + 1)],
        )
        for k, y in enumerate(row):
            v[k] += c * y
    signs = [x > 0 for x in v if x]
    return sum(t != u for t, u in pairwise(signs))


def poly(h, counts):
    p = [0] * 8
    groups = ([h, 1], [h * h, -2 * h, 5], [h, -1], [0, 1], [h * h, 0, 1])
    for i, (q, n) in enumerate(zip(groups, counts)):
        row = [(j + 1) * x * n * (2 if len(q) == 2 else 1) for j, x in enumerate(q[1:])]
        for j, r in enumerate(groups):
            if j != i:
                row = multiply(row, r)
        for k, y in enumerate(row):
            p[k] += y
    while not p[-1]:
        p.pop()
    return p


def stationary(p, precision):
    todo = [(F(-1), F(0)), (F(0), F(1))]
    out = []
    while todo:
        a, b = todo.pop()
        require(
            b - a >= F(1, 2 ** (precision + 40)), "unresolved multiple stationary point"
        )
        count = sign_variations(p, a, b)
        if count == 0:
            continue
        if count == 1:
            sa = evaluate(p, a)
            sb = evaluate(p, b)
            if sa * sb < 0:
                for _ in range(precision):
                    mid = (a + b) / 2
                    v = evaluate(p, mid)
                    if not v:
                        a = b = mid
                        break
                    if v * sa > 0:
                        a = mid
                    else:
                        b = mid
                out.append((a, b))
                continue
        mid = (a + b) / 2
        if evaluate(p, mid) == 0:
            out.append((mid, mid))
        todo.extend(((a, mid), (mid, b)))
    return sorted(out)


def nearlog(t, n=16):
    require(abs(t) < F(1, 2), t)
    v = sum((-1) ** (k + 1) * t**k / k for k in range(1, n + 1))
    err = 2 * abs(t) ** (n + 1) / (n + 1)
    return v - err, v + err


def logx(x):
    x = abs(x)
    e = x.numerator.bit_length() - x.denominator.bit_length()
    ratio = x / F(2) ** e
    if ratio > F(4, 3):
        ratio /= 2
        e += 1
    require(abs(ratio - 1) < F(1, 2), ratio)
    # Use log 2 = log 4/3 + log 3/2. Split the latter before series evaluation.
    parts = [nearlog(v, 104) for v in (F(1, 3), F(1, 4), F(1, 5))]
    L = sum(row[0] for row in parts)
    U = sum(row[1] for row in parts)
    r, s = nearlog(ratio - 1, 100)
    return r + min(e * L, e * U), s + max(e * L, e * U)


def log_at(h, counts, x):
    a, b, c, d, e = counts
    z = x / h
    parts = [
        (a, nearlog(z)),
        (F(b, 2), nearlog(-2 * z + 5 * z * z)),
        (c, nearlog(-z)),
        (F(e, 2), nearlog(z * z)),
    ]
    if d:
        parts.append((d, logx(x)))
    return tuple(sum(k * w[i] for k, w in parts) for i in range(2))


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate field")
    return obj


def certify(h, payload):
    require(type(h) is int and h >= 4096 and h % 4 == 0, "size condition")
    lo, hi = logx(F(h))
    j = lo // 2
    require(hi < 2 * j + 2, "unresolved index")
    n = [2 * h**4 + 4 * h**3, h**4, h**4 + 4 * h**3 + h * j, 1, 1]
    initial = [x // 2 for x in n]
    initial[3] = 1
    moved = h * j // 4
    optimal = initial[:]
    optimal[0] -= moved
    optimal[2] += moved

    def assignment(row):
        return [row, [a - b for a, b in zip(n, row)]]

    point = payload["initial_peak"]["numerators"]
    costs = payload["initial_log_cost"]["numerators"]
    for pair in (point, costs):
        require(
            type(pair) is list and len(pair) == 2 and all(type(x) is int for x in pair),
            "malformed bracket",
        )
    require(point[1] - point[0] == 1 and 0 < costs[1] - costs[0] <= 2, "precision")
    expected = {
        "h": h,
        "j": j,
        "degree_per_factor": sum(n) // 2,
        "root_order": ["-h", "h/(1+2i)", "h", "0", "ih"],
        "initial_counts": assignment(initial),
        "optimal_counts": assignment(optimal),
        "exchanged_pairs": moved,
        "optimal_cost": 1,
        "initial_peak": {"numerators": point, "power_of_two": 60 + h.bit_length()},
        "initial_log_cost": {"numerators": costs, "power_of_two": 60},
    }
    require(
        json.dumps(payload, sort_keys=True) == json.dumps(expected, sort_keys=True),
        "model or allocation",
    )
    number = 0
    for allocation in ("initial_counts", "optimal_counts"):
        for row, coeff in enumerate(payload[allocation]):
            p = poly(h, coeff)
            brackets = stationary(p, 100 + 4 * h.bit_length())
            endpoints = [(F(-1), F(-1)), (F(1), F(1))]
            if not coeff[3]:
                endpoints.append((F(0), F(0)))
            candidates = []
            for a, b in brackets + endpoints:
                x = (a + b) / 2
                if coeff[3]:
                    require(a * b > 0, "isolated from the origin")
                slope = (4 * sum(coeff) / F(h)) + (
                    1 / min(abs(a), abs(b)) if coeff[3] else 0
                )
                lo, hi = log_at(h, coeff, x)
                candidates.append((lo, hi + slope * (b - a), a, b))
            number += len(brackets)
            win = max(candidates)
            require(
                all(win[0] > x[1] for x in candidates if x != win), (h, allocation, row)
            )
            if allocation == "initial_counts" and row == 1:
                end = log_at(h, coeff, F(1))
                left, right = payload["initial_log_cost"]["numerators"]
                require(
                    left <= (win[0] - end[1]) * 2**60
                    and (win[1] - end[0]) * 2**60 <= right,
                    "cost certificate",
                )
                loc = payload["initial_peak"]
                require(
                    loc["numerators"][0] <= win[2] * 2 ** loc["power_of_two"]
                    and win[3] * 2 ** loc["power_of_two"] <= loc["numerators"][1],
                    "root certificate",
                )
            else:
                require(win[2:] == (1, 1), "maximality")
    return number


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("h", type=int)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    try:
        payload = json.loads(
            args.certificate.read_text(encoding="utf-8"), object_pairs_hook=unique
        )
        n = certify(args.h, payload)
        print(f"Verified all four continuous maxima using {n} stationary points.")
    except (KeyError, ValueError, TypeError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
