#!/usr/bin/env python3
"""Optimal root assignments for the ordinary and marker family.

Use "python3 sort.py instance.json -o answer.json --summary".
Coordinates are exact. Each root row is [real part, imaginary part squared,
multiplicity]. Slot and row indices in the certificate start at zero.
"""
import argparse
from collections import Counter
from fractions import Fraction
from math import gcd
import json
from pathlib import Path
import re
import sys

BITS = 40


def unique_object(items):
    result = dict(items)
    if len(result) != len(items):
        raise ValueError("duplicate JSON key")
    return result


def read_input(path):
    text = sys.stdin.read() if path == "-" else Path(path).read_text(encoding="utf-8")
    return json.loads(text, object_pairs_hook=unique_object)


def rational(x):
    if type(x) is int:
        return Fraction(x)
    if type(x) is str and re.fullmatch(r"-?(0|[1-9][0-9]*)(/[1-9][0-9]*)?", x):
        return Fraction(x)
    raise ValueError("coordinates must be integers or strings such as '-2/7'")


def log2_bounds(x, precision):
    """Integer bounds for 2**precision * log2(x), x a rational >= 1.

    Repeatedly square the normalized mantissa, recording each factor of two.
    Each downward truncation at scale S costs less than 2/S in log2. The
    weights of these errors sum to less than two, and the remaining
    mantissa costs less than 2**(-precision). Two output units suffice.
    """
    a, b = x.numerator, x.denominator
    whole = a.bit_length() - b.bit_length()
    if a < b << whole:
        whole -= 1
    b <<= whole
    if a == b:
        return whole << precision, whole << precision
    shift = precision + 4
    mantissa = (a << shift) // b
    bound = 1 << (2 * shift + 1)
    lower = whole
    for _ in range(precision):
        square = mantissa * mantissa
        bit = int(square >= bound)
        lower = (lower << 1) + bit
        mantissa = square >> (shift + bit)
    return lower, lower + 2


def admissible(v, s, left, right):
    """Compare v**left and s**right without expanding huge powers."""
    size = max(left * v.numerator.bit_length(), right * s.numerator.bit_length())
    if size <= 8192:
        return v ** left <= s ** right
    precision = 64 + max(left, right).bit_length()
    while True:
        a, b = log2_bounds(v, precision)
        c, d = log2_bounds(s, precision)
        if left * b <= right * c:
            return True
        if left * a > right * d:
            return False
        # Equality is impossible for rational v and s >= 6. See the README.
        precision *= 2


def describe(data):
    keys = {"roots", "caps", "degrees", "reflect"}
    if type(data) is not dict or set(data) - keys or "roots" not in data:
        raise ValueError("expected roots, one of caps or degrees, and optional reflect")
    if ("caps" in data) == ("degrees" in data):
        raise ValueError("supply exactly one of caps and degrees")
    reflected = data.get("reflect", False)
    if type(reflected) is not bool:
        raise ValueError("reflect must be true or false")
    anchor = -1 if reflected else 1
    roots = data["roots"]
    if type(roots) is not list or not roots:
        raise ValueError("roots must be a nonempty array")
    rows = []
    for j, row in enumerate(roots):
        if type(row) is not list or len(row) != 3:
            raise ValueError(f"row {j} must contain [a, b_squared, count]")
        a, h, count = anchor * rational(row[0]), rational(row[1]), row[2]
        if h < 0 or type(count) is not int or count < 1:
            raise ValueError(f"row {j} has invalid squared height or multiplicity")
        rows.append((a, h, count))
    n = sum(m for _, _, m in rows)
    r = sum(m for a, _, m in rows if a < 0)
    if not (1 <= r and 6 * r <= n):
        raise ValueError("the marker count r must satisfy 1 <= r <= n/6")
    ceiling = (n + r - 1) // r
    caps = data.get("caps", data.get("degrees"))
    exact = "degrees" in data
    if type(caps) is not list or not caps or any(type(c) is not int or c < 0 for c in caps):
        raise ValueError("slot sizes must be a nonempty list of nonnegative integers")
    if sum(caps) < n or (exact and sum(caps) != n):
        raise ValueError("caps must cover n, and prescribed degrees must sum to n")
    if max(caps) > ceiling:
        if exact or min(caps) != max(caps) or len(caps) < r:
            raise ValueError("only common caps with at least r slots may exceed ceil(n/r)")
        caps = [ceiling] * len(caps)
    s = Fraction(n, r)
    divisor = gcd(n - r, 2 * r)
    left, right = (n - r) // divisor, 2 * r // divisor
    gains = {}
    accepted = set()
    for j, (a, h, _) in enumerate(rows):
        if a < 0:
            if (1 + a) ** 2 + h > Fraction(r, 8 * n) ** 2:
                raise ValueError(f"marker row {j} is outside the permitted disk")
            continue
        if 2 * a > 1 or h > 1:
            raise ValueError(f"ordinary row {j} is outside the permitted rectangle")
        v = ((1 + a) ** 2 + h) / ((1 - a) ** 2 + h)
        if v not in accepted:
            if not admissible(v, s, left, right):
                raise ValueError(f"ordinary row {j} has an excessive endpoint ratio")
            accepted.add(v)
        gains[j] = v
    return anchor, n, r, caps, [m for _, _, m in rows], gains


def enclose_cost(factors, n):
    """Pad by one display unit so a separate interval algorithm can replay it."""
    if all(v == 1 for v in factors):
        return {"bits": BITS, "lower": 0, "upper": 0}
    precision = BITS + n.bit_length() + 12
    lower = upper = 0
    for v, m in factors.items():
        a, b = log2_bounds(v, precision)
        lower += m * a
        upper += m * b
    # The factors represent K squared.
    scale = 1 << (precision + 1 - BITS)
    return {"bits": BITS, "lower": max(0, lower // scale - 1),
            "upper": (upper + scale - 1) // scale + 1}


def solve(data):
    anchor, n, r, caps, counts, gains = describe(data)
    slots = [Counter() for _ in caps]
    room = caps[:]
    order = sorted((i for i, c in enumerate(caps) if c), key=lambda i: -caps[i])
    marked = order[:r]
    markers = [j for j in range(len(counts)) if j not in gains]
    ordinary = sorted(gains, key=lambda j: -gains[j])

    def place(i, j, number):
        slots[i][j] += number
        room[i] -= number
        counts[j] -= number

    # Seed every chosen slot before filling any one of them.
    pos = 0
    for i in marked:
        while not counts[markers[pos]]:
            pos += 1
        place(i, markers[pos], 1)
    # Extra markers occur only when every nonempty slot is marked.
    pos = 0
    for j in markers + ordinary:
        while counts[j]:
            while not room[order[pos]]:
                pos += 1
            i = order[pos]
            place(i, j, min(counts[j], room[i]))

    paid = Counter()
    for i in order[len(marked):]:
        for j, count in slots[i].items():
            paid[gains[j]] += count
    return {
        "schema": "ordinary-v1", "anchor": anchor, "n": n, "markers": r,
        "slots": [[[j, m] for j, m in sorted(group.items())] for group in slots],
        "paid_count": sum(paid.values()),
        "K_squared": [[str(v), paid[v]] for v in sorted(paid)],
        "log2_K": enclose_cost(paid, n)
    }


def summary(cert):
    info = cert["log2_K"]
    scale = 1 << info["bits"]
    def endpoint(value, up):
        scaled = (value * 10**10 + (scale - 1 if up else 0)) // scale
        return f"{scaled // 10**10}.{scaled % 10**10:010d}"
    lo = endpoint(info["lower"], False)
    hi = endpoint(info["upper"], True)
    return (f"n = {cert['n']}, markers = {cert['markers']}, "
            f"unmarked occurrences = {cert['paid_count']}, log2(K) in [{lo}, {hi}]")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", help="JSON input or - for standard input")
    parser.add_argument("-o", "--output", default="-", help="certificate file (default stdout)")
    parser.add_argument("--summary", action="store_true", help="print readable bounds to stderr")
    args = parser.parse_args()
    try:
        answer = solve(read_input(args.instance))
        text = json.dumps(answer, indent=2) + "\n"
        if args.output == "-":
            sys.stdout.write(text)
        else:
            if args.instance != "-" and Path(args.instance).resolve() == Path(args.output).resolve():
                raise ValueError("choose a different file for the certificate")
            Path(args.output).write_text(text, encoding="utf-8")
        if args.summary:
            print(summary(answer), file=sys.stderr)
    except (OSError, ValueError, ArithmeticError) as problem:
        parser.error(str(problem))


if __name__ == "__main__":
    main()
