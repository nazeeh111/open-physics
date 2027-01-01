#!/usr/bin/env python3
"""Exact optimal allocation for the three-location family in the article.

Run solve INPUT.json or verify INPUT.json ANSWER.json. Only the standard
library is used. The two endpoint values and the real stationary points
are compared by integer arithmetic, including comparisons between
different quadratic fields. The number of such comparisons is logarithmic
in Q. The integers used in a comparison can have size proportional to q.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
import json
import re
from math import gcd, isqrt
from pathlib import Path
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sign(a):
    return (a > 0) - (a < 0)


def radical_sign(a, b, d):
    """Sign of a + b sqrt(d) for integer a, b and nonnegative integer d."""
    if not b or not d:
        return sign(a)
    if not a or sign(a) == sign(b):
        return sign(b)
    return sign(a) * sign(a*a - b*b*d)


@dataclass(frozen=True, slots=True)
class Surd:
    """The real number (a + b sqrt(d)) / c with c > 0."""
    a: int
    b: int = 0
    d: int = 0
    c: int = 1

    def __post_init__(self):
        require(self.c > 0 and self.d >= 0, "Invalid radical")

    def reduced(self):
        a, b, d, c = self.a, self.b, self.d, self.c
        if b and d:
            root = isqrt(d)
            if root*root == d:
                a += b*root
                b = 0
        if not b or not d:
            b = d = 0
        g = gcd(a, b, c)
        return Surd(a//g, b//g, d, c//g)

    def compare(self, other):
        """Exact sign of self - other."""
        a = self.a * other.c - other.a * self.c
        b = self.b * other.c
        h = -other.b * self.c
        if self.d == other.d:
            return radical_sign(a, b+h, self.d)
        left = radical_sign(a, b, self.d)
        right = sign(h) if other.d else 0
        if not left or not right or left == right:
            return left or right
        # The two terms have opposite signs. Compare their squares.
        return left * radical_sign(a*a+b*b*self.d-h*h*other.d, 2*a*b, self.d)

    def times(self, other):
        require(not self.b or not other.b or self.d == other.d,
                "The two radicals do not belong to one quadratic field")
        d = self.d if self.b else other.d
        return Surd(self.a*other.a+self.b*other.b*d,
                    self.b*other.a+self.a*other.b, d, self.c*other.c)

    def power(self, exponent):
        require(exponent >= 0, "Negative exponent")
        p = Surd(1)
        x = self
        while exponent:
            if exponent % 2:
                p = p.times(x)
            exponent //= 2
            if exponent:
                x = x.times(x)
        return p

    def floor_scaled(self, scale):
        """Compute floor(scale * self), with no decimal approximation."""
        square = (self.b*scale)**2*self.d
        r = isqrt(square)
        if self.b < 0:
            r = -r - int(r*r < square)
        return (self.a*scale + r)//self.c

    def json(self):
        z = self.reduced()
        return dict(a=z.a, b=z.b, d=z.d, c=z.c)


def rational(x):
    return Surd(x.numerator, c=x.denominator)


def critical_points(h, j, l, B):
    """Return all candidates on [-1,1] for |L|^h |x|^j W^l."""
    yield Surd(-1)
    yield Surd(1)
    yield Surd(0)
    a, b = B.numerator + B.denominator, B.numerator - B.denominator
    linear = (j+l)*b - (j+h)*a
    quad = (j+l+h)*b
    discriminant = linear*linear + 4*quad*j*a
    if not quad:
        return
    for direction in (-1, 1):
        x = Surd(linear, direction, discriminant, 2*quad).reduced()
        if x.compare(Surd(-1)) > 0 and x.compare(Surd(1)) < 0:
            yield x


def magnitude(h, j, l, B, x):
    """Evaluate the nonnegative modulus at a real quadratic x in [-1,1]."""
    a, b = B.numerator + B.denominator, B.numerator - B.denominator
    side = x.compare(Surd(0))
    marker = Surd(x.c-x.a, -x.b, x.d, 2*x.c).reduced()
    center = Surd(side*x.a, side*x.b, x.d, x.c).reduced()
    far = Surd(a*x.c + b*x.a, b*x.b, x.d, 2*B.denominator*x.c).reduced()
    return marker.power(h).times(center.power(j)).times(far.power(l))


def norm(h, j, l, B):
    """Maximum on the whole real interval and the point attaining it."""
    if not h:
        return rational(B).power(l), Surd(1)
    best = Surd(1)
    where = Surd(-1)
    for x in critical_points(h, j, l, B):
        value = magnitude(h, j, l, B, x)
        if value.compare(best) > 0:
            best, where = value, x
    return best, where


def upper_index(Q):
    """Least integer J with J^4 >= Q^3."""
    j = isqrt(isqrt(Q**3))
    return j + (j**4 < Q**3)


def grid_value(k, q, Q, bits):
    """Largest dyadic B of given denominator with B^N <= (m/r)^r."""
    r, m = k//2, k*Q
    N = k*q-m-r
    den = 2**bits
    lo, hi = den, 2*den
    target = den**N * m**r
    mult = r**r
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**N * mult <= target:
            lo = mid
        else:
            hi = mid
    require(lo > den, "The dyadic grid contains no admissible B > 1")
    return Fraction(lo, den)


def decimal_or_hex(value):
    """Read a positive B component, also accepting canonical hexadecimal."""
    if type(value) is str and re.fullmatch(r"0x[1-9a-f][0-9a-f]*", value):
        return int(value, 16)
    require(type(value) is int, "B components must be integers or positive hex strings")
    return value


def safe_numbers(value):
    """Use signed hexadecimal for large output integers, at every nesting level."""
    if type(value) is int and value.bit_length() >= 12000:
        return hex(value)
    if isinstance(value, dict):
        return {key: safe_numbers(item) for key, item in value.items()}
    if isinstance(value, list):
        return [safe_numbers(item) for item in value]
    return value


def read_input(data):
    require(type(data) is dict, "Expected a JSON object")
    require(set(data) in ({"k", "q", "Q", "B"}, {"k", "q", "Q", "bits"}),
            "Use exactly k, q, Q and either B or bits")
    k, q, Q = (data[key] for key in ("k", "q", "Q"))
    require(all(type(i) is int for i in (k, q, Q)), "k, q and Q must be integers")
    require(k >= 2 and Q >= 4 and q >= 4*Q, "Require k >= 2, Q >= 4 and q >= 4Q")
    r, m = k//2, k*Q
    N = k*q-m-r
    if "bits" in data:
        bits = data["bits"]
        require(type(bits) is int and bits > 0, "bits must be a positive integer")
        B = grid_value(k, q, Q, bits)
    else:
        B = data["B"]
        require(type(B) is list and len(B) == 2, "Expected B as a two-element list")
        B = [decimal_or_hex(item) for item in B]
        require(0 < B[1] < B[0] < 2*B[1],
                "B must be [numerator, denominator] with 1 < B < 2")
        B = Fraction(B[0], B[1])
        require(B.numerator**N * r**r <= B.denominator**N * m**r,
                "B^N exceeds (m/r)^r")
    return k, q, Q, B


def solve(data):
    k, q, Q, B = read_input(data)
    r, m = k//2, k*Q
    N = k*q-m-r
    D = (k-r)*q-m

    @lru_cache(maxsize=None)
    def penalty(j):
        val, x = norm(1, j, q-j-1, B)
        return rational(B).power(j).times(val), x

    left, right = 0, upper_index(Q)
    path = []
    while left < right:
        mid = (left+right)//2
        cmp = penalty(mid)[0].compare(penalty(mid+1)[0])
        path.append([mid, cmp])
        if cmp <= 0:
            right = mid
        else:
            left = mid+1
    j = left
    H, x = penalty(j)
    # Distribute the remaining central copies as equally as possible.
    j0, rem = divmod(m-r*j, k-r)
    groups = [[r, 1, j, q-j-1]]
    for number, count in ((k-r-rem, j0), (rem, j0+1)):
        if number:
            groups.append([number, 0, count, q-count])
    require(all(min(row) >= 0 and sum(row[1:]) == q for row in groups),
            "Internal allocation check failed")
    totals = [sum(row[0]*row[i] for row in groups) for i in range(1, 4)]
    require(totals == [r, m, N], "Internal total check failed")
    value = rational(B).power(D).times(H.power(r))
    digits = 10
    floor = value.floor_scaled(10**digits)
    return safe_numbers({
        "k": k, "q": q, "Q": Q, "n": k*q, "B": [B.numerator, B.denominator],
        "counts": [r, m, N], "groups": groups, "j": j,
        "peak": x.json(), "comparisons": path, "D": D,
        "ratio_floor": floor,
        "decimal_places": digits,
    })


def unique_object(pairs):
    answer = {}
    for key, value in pairs:
        require(key not in answer, f"Duplicate key {key!r}")
        answer[key] = value
    return answer


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_object)


def canonical(answer):
    return json.dumps(answer, sort_keys=True, indent=2, allow_nan=False)


def main():
    parser = ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    for name in ("solve", "verify"):
        p = sub.add_parser(name)
        p.add_argument("input", type=Path)
        if name == "verify":
            p.add_argument("answer", type=Path)
    args = parser.parse_args()
    try:
        result = solve(read_json(args.input))
        if args.command == "verify":
            require(canonical(read_json(args.answer)) == canonical(result),
                    "Answer differs from the exact recomputation")
            print("Verified allocation and norm ratio by exact recomputation.")
        else:
            print(canonical(result))
    except (OSError, ValueError, OverflowError, RecursionError) as exc:
        print(f"Error. {exc}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
