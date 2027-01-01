"""Certified compressed two-location family for the distant-root lower bound.

python3 -BSO software/witness.py 986 14 --bits 35
A certificate records an isolating interval for the exact shift, the
multiplicity allocation, and the exact positive rational power for K_2.
"""

import argparse
import json
from fractions import Fraction as F
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def series(y, order):
    """Lower and upper bounds for atanh y with 0 <= y <= 1/3."""
    require(0 <= y <= F(1, 3), "argument outside the proven series range")
    yy = y * y
    p = y
    lo = F(0)
    for j in range(order):
        lo += p / (2 * j + 1)
        p *= yy
    return lo, lo + p / ((2 * order + 1) * (1 - yy))


def log_bounds(value, order):
    k = value.numerator.bit_length() - value.denominator.bit_length()
    if value < 2**k:
        k -= 1
    r = value / (2**k)
    require(1 <= r <= 2, "failed range reduction")
    return tuple(
        2 * k * a + 2 * b
        for a, b in zip(series(F(1, 3), order), series((r - 1) / (r + 1), order))
    )


def side(a, n, radius, target, bits):
    """Sign of the calibration equation at rational a, with positive logs."""
    y = 2 * a / (1 + radius**2 + a * a)
    order = max(6, (bits + 5) // 3)
    while True:
        lo, hi = log_bounds(target, order)
        left, right = series(y, order)
        if (n - 1) * right < lo:
            return -1
        if (n - 1) * left > hi:
            return 1
        # No rational a can be an exact root. The reduced denominator of
        # the (n-1)st power of the nonintegral rational ratio is at least
        # 2^(n-1), whereas the denominator of target^2 is <=(1+radius^2)^2.
        # At a=0 the ratio is one and target>=4.
        order *= 2


def certificate(n, radius, bits, lo):
    target = F(n - 1, 1 + radius**2)
    d = n // 2
    return {
        "degree": n,
        "height": radius,
        "bits": bits,
        "a_numerators": [lo, lo + 1],
        "marked_factor": {"minus_one": 1, "shifted": n - d - 1},
        "other_factor": {"minus_one": 0, "shifted": d},
        "cost": {"base": [target.numerator, target.denominator], "power": [d, n - 1]},
    }


def validate_parameters(n, radius, bits):
    require(
        type(n) is int and type(radius) is int and type(bits) is int,
        "integers required",
    )
    require(
        radius >= 13 and n - 1 >= 4 * (1 + radius**2),
        "need R >= 13 and n-1 >= 4(1+R^2)",
    )
    require(bits >= 1, "need at least one precision bit")


def solve(n, radius, bits):
    validate_parameters(n, radius, bits)
    target = F(n - 1, 1 + radius**2)
    lo, hi = 0, 2**bits
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if side(F(mid, 2**bits), n, radius, target, bits) < 0:
            lo = mid
        else:
            hi = mid
    return certificate(n, radius, bits, lo)


def validate(data):
    require(type(data) is dict, "expecting a JSON object")
    n, radius, bits = data["degree"], data["height"], data["bits"]
    validate_parameters(n, radius, bits)
    pair = data["a_numerators"]
    require(
        type(pair) is list and len(pair) == 2 and all(type(t) is int for t in pair),
        "two integer enclosure numerators required",
    )
    lo, hi = pair
    require(0 <= lo < hi <= 2**bits and hi - lo == 1, "malformed enclosure")
    # Check the exact input, count allocation and cost fields including types.
    expected = certificate(n, radius, bits, lo)
    require(
        json.dumps(data, sort_keys=True) == json.dumps(expected, sort_keys=True),
        "unexpected count, cost, field or type",
    )
    target = F(n - 1, 1 + radius**2)
    require(
        side(F(lo, 2**bits), n, radius, target, bits) == -1
        and side(F(hi, 2**bits), n, radius, target, bits) == 1,
        "the proposed interval fails to bracket the root",
    )
    require(F(n - 1, 2 * (radius**2 + 4)) >= target / 4, "peak inequality")
    require((n // 2) * 2 >= n - 1, "lower exponent")


def unambiguous(pairs):
    values = dict(pairs)
    require(len(values) == len(pairs), "duplicate JSON key")
    return values


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("R", type=int)
    parser.add_argument("--bits", type=int, default=35)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    try:
        if args.check:
            data = json.loads(
                args.check.read_text(encoding="utf-8"), object_pairs_hook=unambiguous
            )
            require(
                (data["degree"], data["height"], data["bits"])
                == (args.n, args.R, args.bits),
                "certificate is for different parameters",
            )
            validate(data)
            print("Verified the shift enclosure, factor counts and exact cost.")
        else:
            data = solve(args.n, args.R, args.bits)
            validate(data)
            print(json.dumps(data, indent=2, sort_keys=True))
    except (ValueError, KeyError, TypeError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
