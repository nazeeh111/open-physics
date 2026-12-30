"""Verify a radius certificate for the canonical three-site family.

Run python3 radius_check.py k q r D certificate.json, or use - for stdin.
The in-file parameters must agree with the command line. See README.md.
"""

import argparse
import json
import re
import sys
from fractions import Fraction
from math import gcd
from pathlib import Path


def need(ok, why):
    if not ok:
        raise ValueError(why)


def rational(text):
    """Allow nonnegative integers, fractions and finite decimal strings."""
    if not re.fullmatch(r"[0-9]+(?:/[0-9]+|\.[0-9]+)?", text):
        raise argparse.ArgumentTypeError("expected a nonnegative rational radius")
    try:
        return Fraction(text)
    except (ValueError, ZeroDivisionError) as exc:
        raise argparse.ArgumentTypeError("invalid radius") from exc


def parameters(parser):
    parser.add_argument("k", type=int, help="number of factors, k >= 2")
    parser.add_argument("q", type=int, help="degree of each factor, q >= 2")
    parser.add_argument(
        "r", type=int, help="number of factors left without -1 in an optimal table, 1 <= r < k"
    )
    parser.add_argument("D", type=rational, help="count radius, e.g. 3/4")


def inputs(k, q, r, D):
    need(all(type(x) is int for x in (k, q, r)) and 1 <= r < k and q >= 2, "bad k, q or r")
    need(type(D) in (int, Fraction) and D >= 0, "need an exact nonnegative radius")
    return {"k": k, "q": q, "r": r, "D": [D.numerator, D.denominator]}


def pair(a, b):
    h = gcd(a, b)
    return [a // h, b // h]


def scaled_log_ratio(x, y, p):
    """Enclose 2^p log(x/y) for positive integers y <= x <= 2y."""
    u, v = x - y, x + y
    a = (u << p) // v
    lo = 0
    for j in range(p):
        lo += 2 * a // (2 * j + 1)
        a = a * u * u // (v * v)
    return lo, lo + 4 * p + 1


def cost_interval(k, q, M, bits):
    need(type(bits) is int and 1 <= bits <= 4096, "bits must be in 1..4096")
    if M == 0:
        return {"power": bits, "lower": 0, "upper": 0}
    d = (2 * q).bit_length() - 1
    p0 = bits + k.bit_length() + (d + 1).bit_length()
    p = p0 + p0.bit_length() + 10
    a, b = scaled_log_ratio(2, 1, p)
    c, h = scaled_log_ratio(2 * q, 1 << d, p)
    lo = M * (d * a + c) // (q - 1)
    hi = -((-M * (d * b + h)) // (q - 1))
    need(0 <= lo <= hi and (hi - lo) << bits <= 1 << p, "bad log interval")
    return {"power": p, "lower": lo, "upper": hi}


def verify(k, q, r, D, doc, bits=48):
    expected = inputs(k, q, r, D)
    need(type(bits) is int and 1 <= bits <= 4096, "bits must be in 1..4096")
    need(
        type(doc) is dict
        and set(doc) == {"format", "input", "rows"}
        and doc["format"] == "radius-1",
        "unknown certificate",
    )
    data = doc["input"]
    need(
        type(data) is dict
        and data == expected
        and all(type(data[j]) is int for j in ("k", "q", "r"))
        and all(type(x) is int for x in data["D"]),
        "different problem",
    )
    rows = doc["rows"]
    need(type(rows) is list and len(rows) <= 4, "expected at most four row types")
    s = k - r
    wanted = (r * q, s * (q - 1), s)
    cutoff = max((max(m % k, k - m % k) for m in wanted if m % k), default=0)
    cap = k * D.numerator // D.denominator
    report = {"input": expected, "minimum_radius": pair(cutoff, k), "feasible": cap >= cutoff}
    if cap < cutoff:
        need(not rows, "infeasible cap requires empty rows")
        return report
    need(rows, "empty table for a feasible cap")
    slots = bad = 0
    have = [0, 0, 0]
    peaks = []
    for record in rows:
        need(type(record) is dict and set(record) == {"counts", "times"}, "bad record")
        v, t = record["counts"], record["times"]
        need(
            type(v) is list
            and len(v) == 3
            and all(type(x) is int and x >= 0 for x in v)
            and sum(v) == q,
            "bad row sum or entry",
        )
        need(type(t) is int and 1 <= t <= k, "bad row frequency")
        for j in range(3):
            need(abs(k * v[j] - wanted[j]) <= cap, "radius violated")
            have[j] += v[j] * t
        slots += t
        gain = 0 if v[2] else v[1]
        peaks.append({"at": -1 if gain else 1, "norm_power": gain})
        bad += t * gain
    need(slots == k and tuple(have) == wanted, "wrong totals")
    # Every table has at least r uncovered rows. Their missed zeros
    # are forced both by their own upper bounds and by the remaining
    # rows' lower bounds. The resulting lower bound applies to all tables.
    z = max(0, -((cap - r * q) // k))
    Z = min(q, (cap + r * q) // k)
    certificate = max(r * (q - Z), s * z)
    need(bad == certificate, "table has not attained the lower bound")
    return {
        **report,
        "row_peaks": peaks,
        "forced_count": bad,
        "base": 2 * q,
        "K_exponent": pair(bad, q - 1),
        "A_exponent": pair(2 * bad, q - 1),
        "range_exponent": pair(4 * bad, q - 1),
        "log_K": cost_interval(k, q, bad, bits),
    }


def unique_fields(items):
    data = dict(items)
    need(len(data) == len(items), "repeated JSON key")
    return data


def no_decimal(number):
    raise ValueError("only integer numbers in certificates")


def read(text):
    return json.loads(
        text, object_pairs_hook=unique_fields, parse_float=no_decimal, parse_constant=no_decimal
    )


def format_doc(doc):
    return json.dumps(doc, sort_keys=True, separators=(",", ":"), allow_nan=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parameters(parser)
    parser.add_argument("file", help="certificate path, or - for stdin")
    parser.add_argument(
        "--bits", type=int, default=48, help="absolute log precision (default 48)"
    )
    a = parser.parse_args()
    try:
        text = sys.stdin.read() if a.file == "-" else Path(a.file).read_text(encoding="utf-8")
        doc = read(text)
        print(format_doc(verify(a.k, a.q, a.r, a.D, doc, a.bits)))
    except (OSError, ValueError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
