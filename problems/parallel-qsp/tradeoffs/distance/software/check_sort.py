#!/usr/bin/env python3
"""Verify an ordinary-v1 certificate independently of sort.py.

No root expansion and no sampling of the interval are used. Accepted
assignments attain the counting lower bound. For each marked slot, the
continuous inequality is checked through its explicit sufficient hypotheses.
"""
import argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
import heapq
import json
import sys
from pathlib import Path


def require(test, reason):
    if not test:
        raise ValueError(reason)


def integer(x):
    return type(x) is int


def parse_number(x):
    if integer(x):
        return Fraction(x)
    require(type(x) is str and x.isascii(), "a rational coordinate is required")
    parts = x.split("/")
    require(1 <= len(parts) <= 2, "invalid rational syntax")
    digits = parts[0][1:] if parts[0].startswith("-") else parts[0]
    require(digits.isdigit() and (digits == "0" or digits[0] != "0"), "invalid numerator")
    if len(parts) == 2:
        require(parts[1].isdigit() and parts[1][0] != "0", "invalid denominator")
    return Fraction(x)


def load(name):
    def no_repeats(pairs):
        obj = {}
        for k, value in pairs:
            require(k not in obj, "repeated field " + k)
            obj[k] = value
        return obj
    raw = sys.stdin.read() if name == "-" else Path(name).read_text(encoding="utf-8")
    return json.loads(raw, object_pairs_hook=no_repeats)


def natural_log(p, q, bits):
    """Enclose 2**bits ln(p/q) by an integer interval, q <= p <= 2q.

    For z=(p-q)/(p+q) <= 1/3, ln(p/q) = 2 atanh(z). The scaled odd
    powers rounded down by the recurrence err by less than 9/8. Thus
    each scaled summand errs by less than four, and the omitted tail
    by less than one, since 9**terms >= 2**bits.
    """
    if p == q:
        return 0, 0
    z_num, z_den = p - q, p + q
    power = (z_num << bits) // z_den
    top, bottom = z_num * z_num, z_den * z_den
    terms = (bits + 2) // 3
    total = 0
    for i in range(terms):
        total += 2 * power // (2 * i + 1)
        power = (power * top) // bottom
    return total, total + 4 * terms + 1


@lru_cache(maxsize=16384)
def logarithm(v, bits):
    """Independent bounds for 2**bits log2(v), v >= 1."""
    p, q = v.numerator, v.denominator
    shift = (p // q).bit_length() - 1
    a, b = natural_log(p, q << shift, bits)
    c, d = natural_log(2, 1, bits)
    base = shift << bits
    return base + (a << bits) // d, base + ((b << bits) + c - 1) // c


def within_threshold(v, n, r):
    # Comparing log2(v) * (n-r) against log2(n/r) * 2r is strict
    # for rational v when n >= 6r. The README proves termination.
    s = Fraction(n, r)
    bits = 72 + 2 * n.bit_length()
    while True:
        vl, vu = logarithm(v, bits)
        sl, su = logarithm(s, bits)
        if vu * (n - r) <= 2 * r * sl:
            return True
        if vl * (n - r) > 2 * r * su:
            return False
        bits *= 2


def verify_bound(box, paid, n):
    require(type(box) is dict and set(box) == {"bits", "lower", "upper"},
            "invalid log2_K interval")
    require(all(integer(v) for v in box.values()) and box["bits"] == 40,
            "the certificate must use 40 fractional bits")
    low, high = box["lower"], box["upper"]
    require(0 <= low <= high <= low + 4, "log2_K interval is reversed or too wide")
    if all(v == 1 for v in paid):
        require(low == high == 0, "the exact unit cost should be reported")
        return
    bits = 72 + 2 * n.bit_length()
    lower = upper = 0
    for v, count in paid.items():
        l, u = logarithm(v, bits)
        lower += l * count
        upper += u * count
    scale = 1 << (bits + 1 - box["bits"])
    require(low * scale <= lower and upper <= high * scale, "invalid log2_K bounds")


def verify(data, answer):
    require(type(data) is dict, "input must be an object")
    fields = set(data) - {"reflect"}
    require(fields in ({"roots", "caps"}, {"roots", "degrees"}), "invalid input fields")
    reflection = data.get("reflect", False)
    require(type(reflection) is bool, "reflection must be Boolean")
    rows = data["roots"]
    require(type(rows) is list and rows, "missing root rows")
    locations, counts = [], []
    for row in rows:
        require(type(row) is list and len(row) == 3, "root rows must be triples")
        x, y = parse_number(row[0]), parse_number(row[1])
        require(y >= 0 and integer(row[2]) and row[2] > 0, "invalid root row")
        locations.append((-x if reflection else x, y))
        counts.append(row[2])
    n = sum(counts)
    marker = [x < 0 for x, _ in locations]
    r = sum(m for m, flag in zip(counts, marker) if flag)
    require(0 < r <= n // 6, "invalid marker population")

    prescribed = "degrees" in data
    limits = data["degrees" if prescribed else "caps"]
    require(type(limits) is list and limits and all(integer(q) and q >= 0 for q in limits),
            "invalid slot limits")
    require(sum(limits) == n if prescribed else sum(limits) >= n, "infeasible total")
    common = not prescribed and len(set(limits)) == 1 and len(limits) >= r
    require(common or (max(limits) - 1) * r < n, "unsupported slot limit")

    # The full list and each slot are normalized at the indicated endpoint.
    # On the other half of the interval, y = 1+x, a marker is bounded by
    # (y+1/(8s))/(2-1/(8s)) and an ordinary factor by beta*exp(-y/3).
    # The product fits under one for at most s ordinary factors per marker.
    # These rational constants certify the endpoint t=s of that inequality
    # using B <= 3/2 and e > 8/3. The other endpoint t=0 is immediate.
    require(Fraction(3, 2)**5 > 6 and
            Fraction(3, 2) * (Fraction(9, 8) + Fraction(1, 8)) < 2 - Fraction(r, 8*n),
            "inconsistent envelope constants")
    values = []
    for j, (x, h) in enumerate(locations):
        if marker[j]:
            require(((x + 1)**2 + h) * (8*n)**2 <= r*r, "marker outside disk")
            values.append(None)
            continue
        require(x <= Fraction(1, 2) and h <= 1, "ordinary root outside rectangle")
        # v is beta squared. Check the final value and initial derivative
        # of the ordinary log envelope directly, including the zero case.
        t = 1 + x
        require(2*(x*x+h) <= t*t+h and 6*(t*t+h) <= 13*t,
                "ordinary envelope conditions failed")
        v = 1 + 4*x / ((1-x)**2+h)
        require(within_threshold(v, n, r), "gain exceeds threshold")
        values.append(v)
    # The full list has (n-r)/r = s-1 ordinary factors per marker.

    keys = {"schema", "anchor", "n", "markers", "slots", "paid_count", "K_squared", "log2_K"}
    require(type(answer) is dict and set(answer) == keys and answer["schema"] == "ordinary-v1",
            "invalid certificate schema")
    for name, expected in (("n", n), ("markers", r), ("anchor", -1 if reflection else 1)):
        require(integer(answer[name]) and answer[name] == expected, "invalid " + name)
    allocation = answer["slots"]
    require(type(allocation) is list and len(allocation) == len(limits), "wrong slot count")
    paid = defaultdict(int)
    covered = []
    used = [0] * len(rows)
    for i, group in enumerate(allocation):
        require(type(group) is list, "each slot must be a list")
        previous = -1
        size = marked = 0
        for pair in group:
            require(type(pair) is list and len(pair) == 2, "expected [row,count]")
            j, m = pair
            require(integer(j) and previous < j < len(rows), "row indices must increase")
            require(integer(m) and m > 0, "counts must be positive integers")
            previous = j
            size += m
            used[j] += m
            if marker[j]:
                marked += m
        require(size == limits[i] if prescribed else size <= limits[i],
                f"slot {i} violates its degree constraint")
        if marked:
            require((size - marked) * r <= n * marked, "unproved marked-slot norm")
            covered.extend(values[j] for j, _ in group if not marker[j])
        else:
            for j, m in group:
                paid[values[j]] += m
    require(used == counts, "root multiplicities do not match")

    # This checks the optimality conditions, without replaying the allocation.
    minimum = max(0, n - sum(heapq.nlargest(r, limits)))
    require(integer(answer["paid_count"]) and sum(paid.values()) == answer["paid_count"] == minimum,
            "unmarked count misses the lower bound")
    if paid and covered:
        require(max(paid) <= min(covered), "a smaller endpoint ratio was sheltered")
    claimed = answer["K_squared"]
    require(type(claimed) is list and len(claimed) == len(paid), "wrong number of cost terms")
    for item, v in zip(claimed, sorted(paid)):
        require(type(item) is list and len(item) == 2 and item[0] == str(v)
                and integer(item[1]) and item[1] == paid[v], "incorrect exact squared cost")
    verify_bound(answer["log2_K"], paid, n)
    return n, minimum


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", help="JSON instance")
    parser.add_argument("certificate", help="JSON certificate or - for standard input")
    args = parser.parse_args()
    try:
        n, paid = verify(load(args.instance), load(args.certificate))
    except (OSError, ArithmeticError, ValueError) as problem:
        parser.error(str(problem))
    print(f"Verified degree {n}, all slot norms and the optimal cost ({paid} unmarked).")


if __name__ == "__main__":
    main()
