"""Verify a two-site allocation and enclose its continuous norm cost.

Input coordinates may be integers, decimal strings or fractions. The
allocation JSON comes from universal.py. No search runs in this checker.
"""

import re
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from json import dumps, loads

from universal import read_certificate, require, verify
from upper_checks import stationary


def coordinate(raw):
    if type(raw) is int:
        return Q(raw)
    if type(raw) is Q:
        return raw
    require(
        type(raw) is str
        and re.fullmatch(r"[-+]?(?:[0-9]+(?:\.[0-9]+)?|[0-9]+/[1-9][0-9]*)", raw),
        "use an integer, ordinary decimal or fraction with positive denominator",
    )
    return Q(raw)


def atanh_pair(a, b, unit):
    """Enclose 2 atanh(a/b) in integer multiples of 1/unit."""
    require(b > 0 and 0 <= 3 * a <= b, "series argument")
    l, u = a * unit // b, -(-a * unit // b)
    x, y = l * l // unit, -(-u * u // unit)
    odd, lo, hi = 1, 0, 0
    while u > 2:
        lo += l // odd
        hi -= -u // odd
        l, u = l * x // unit, -(-u * y // unit)
        odd += 2
    return 2 * lo, 2 * hi + 3 * u


@lru_cache(maxsize=32)
def log_two(unit):
    return atanh_pair(1, 3, unit)


def half_log(value, p):
    """log(sqrt(value)), rounded outwards on a 2**(-p) grid."""
    require(value > 0, "nonpositive log argument")
    a, b = value.numerator, value.denominator
    e = a.bit_length() - b.bit_length()
    a <<= max(-e, 0)
    b <<= max(e, 0)
    if a < b:
        a *= 2
        e -= 1
    guard = 12 + p.bit_length() + abs(e).bit_length()
    while True:
        unit = 1 << (p + guard)
        x, y = atanh_pair(a - b, a + b, unit)
        l, h = log_two(unit)
        lo = (x + min(e * l, e * h)) >> (guard + 1)
        hi = -((-(y + max(e * l, e * h))) >> (guard + 1))
        if hi - lo <= 2:
            return lo, hi
        guard *= 2


def norm(roots, d, i, p):
    """Enclose log ||(x-z1)^i (x-z2)^(d-i)|| in units 2**(-p)."""
    if d == 0:
        return [0, 0]
    counts = (i, d - i)
    depth = p + 8
    while True:
        lows, highs = [], []
        for left, right in stationary(roots, counts, depth):
            x = (left + right) / 2
            lo = hi = 0
            for m, (a, b) in zip(counts, roots, strict=True):
                if not m:
                    continue
                peak = max((left - a) ** 2, (right - a) ** 2) + b * b
                if not peak:
                    lo = hi = None
                    break
                hi += m * half_log(peak, p)[1]
                sample = (x - a) ** 2 + b * b
                if not sample:
                    lo = None
                elif lo is not None:
                    lo += m * half_log(sample, p)[0]
            if hi is not None:
                highs.append(hi)
            if lo is not None:
                lows.append(lo)
        if lows and max(highs) - max(lows) <= 4 * d:
            return [max(lows), max(highs)]
        depth *= 2


def certify(n, m, k, q, report, roots, bits=48):
    """Verify the count certificate and compute the interval for the optimum."""
    verify(n, m, k, q, report)
    require(type(bits) is int and bits >= 1, "positive precision required")
    require(
        type(roots) in (list, tuple)
        and len(roots) == 2
        and all(type(z) in (list, tuple) and len(z) == 2 for z in roots),
        "need two pairs (real,imaginary)",
    )
    zs = tuple(tuple(coordinate(v) for v in z) for z in roots)
    p = bits + n.bit_length() + 3
    whole = norm(zs, n, m, p)
    low, high = -whole[1], -whole[0]
    slots = []
    for reps, d, i in report["rows"]:
        price = norm(zs, d, i, p)
        slots.append(price)
        low += reps * price[0]
        high += reps * price[1]
    low = max(0, low)
    require(0 <= low <= high <= low + (1 << (p - bits)), "invalid log interval")
    return dict(
        n=n,
        m=m,
        k=k,
        q=q,
        roots=[[str(a), str(b)] for a, b in zs],
        allocation=report,
        denominator_power=p,
        log_norms=slots,
        log_full=whole,
        log_K=[low, high],
    )


def main():
    parser = ArgumentParser(description=__doc__)
    for key in ("n", "m", "k", "q"):
        parser.add_argument(key, type=int)
    parser.add_argument("certificate", help="path to allocation JSON or - for stdin")
    parser.add_argument(
        "--sites", required=True, help='two pairs as JSON, e.g. [[1,0],["-1/2","1/4"]]'
    )
    parser.add_argument("--bits", type=int, default=48)
    args = parser.parse_args()
    try:
        roots = loads(args.sites)
        report = read_certificate(args.certificate)
        result = certify(args.n, args.m, args.k, args.q, report, roots, args.bits)
        print(dumps(result, separators=(",", ":")))
    except (OSError, ValueError, RecursionError) as err:
        parser.error(str(err))


if __name__ == "__main__":
    main()
