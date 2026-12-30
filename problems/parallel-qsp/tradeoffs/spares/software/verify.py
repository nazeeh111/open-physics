"""Verify a sparse-slot certificate on the full interval with integer arithmetic.

The default target is T_k(x)^2. Optional inputs are rational polynomials
in y=x^2. A record gives monomial weights and signed dual masses.
This reader imports no optimizer.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from math import comb, lcm
from pathlib import Path
import json
import re

VERSION = "spare-weight-1"


def need(ok, label):
    if not ok:
        raise ValueError(label)


def fraction(value):
    need(type(value) is str and 0 < len(value) <= 6500, "expected rational string")
    need(re.fullmatch(r"-?[0-9]{1,3200}(?:/[1-9][0-9]{0,3199})?", value),
         "fraction syntax")
    x = Q(value)
    need(str(x) == value, "noncanonical rational")
    return x


def argument(text):
    need(re.fullmatch(r"[0-9]+(?:/[1-9][0-9]*|\.[0-9]+)?", text) and len(text) <= 128,
         "expected an integer, fraction or decimal")
    return Q(text)


def fields(items):
    obj = dict(items)
    need(len(obj) == len(items), "repeated key")
    return obj


def bad(_):
    raise ValueError("unexpected number")


def read(path):
    with Path(path).open("rb") as f:
        data = f.read(1_000_001)
    need(len(data) <= 1_000_000, "file length")
    return json.loads(data.decode("ascii"), object_pairs_hook=fields,
                      parse_float=bad, parse_constant=bad)


def value(k, y):
    # T_k(x)^2 = (1+T_k(2y-1))/2, evaluated by the three-term recurrence.
    t = 2 * y - 1
    a, b = 1, t
    for _ in range(1, k):
        a, b = b, 2 * t * b - a
    return (1 + b) / 2


def coefficients(path, k):
    need(type(k) is int and 1 <= k <= 32, "target degree")
    if path is None:
        return None
    seq = read(path)
    need(type(seq) is list and len(seq) == k + 1, "target length")
    return request(list(map(fraction, seq)), k)


def request(seq, k):
    need(type(seq) in (tuple, list) and len(seq) == k + 1, "target length")
    need(all(type(x) in (int, Q) and max(abs(x.numerator).bit_length(),
             x.denominator.bit_length()) <= 256 for x in seq) and seq[-1] != 0,
         "target entries and leading coefficient")
    need(lcm(*(x.denominator for x in seq)).bit_length() <= 512, "target denominator")
    return [Q(v) for v in seq]


def target(k):
    # Shifted polynomial from the Chebyshev differential equation.
    coeff = [(-1)**k]
    for j in range(k):
        a = -2 * (k - j) * (k + j) * coeff[-1]
        b = (j + 1) * (2 * j + 1)
        need(a % b == 0, "nonintegral Chebyshev recurrence")
        coeff.append(a // b)
    coeff[0] += 1
    need(all(c % 2 == 0 for c in coeff), "nonintegral target")
    return [c // 2 for c in coeff]


def split(row):
    # Both children are scaled by 2^m relative to their parent.
    m = len(row) - 1
    left, right = [row[0] << m], [row[-1] << m]
    for j in range(1, m + 1):
        row = [u + v for u, v in zip(row, row[1:])]
        left.append(row[0] << (m - j))
        right.append(row[-1] << (m - j))
    return left, right[::-1]


def check_interval(power, delta):
    """Enclose a real polynomial on [0,1] via a complete binary subdivision."""
    m = len(power) - 1
    den = lcm(delta.denominator, *(c.denominator for c in power))
    need(den.bit_length() <= 15000, "coefficient denominator")
    den *= lcm(*(comb(m, j) for j in range(m + 1)))
    row = [0] * (m + 1)
    for j, c in enumerate(power):
        num = c.numerator * (den // (c.denominator * comb(m, j)))
        for i in range(j, m + 1):
            row[i] += comb(i, j) * num
    stack = [(row, delta.numerator * (den // delta.denominator), 0)]
    leaves = 0
    while stack:
        row, bound, depth = stack.pop()
        need(max(abs(row[0]), abs(row[-1])) <= bound, "error at a vertex")
        if all(abs(x) <= bound for x in row):
            leaves += 1
            need(leaves <= 30000, "leaf limit")
        else:
            need(depth < 112, "inconclusive subdivision")
            for half in split(row):
                stack.append((half, bound << m, depth + 1))
    return leaves


def verify(doc, k, s, delta, gap=None, other=None):
    need(type(k) is int and 1 <= k <= 32 and type(s) is int and 0 <= s <= 16,
         "degree range")
    need(type(delta) in (Q, int) and 0 <= delta <= 1, "error")
    need(gap is None or (type(gap) in (Q, int) and gap >= 0), "gap")
    need(type(doc) is dict and set(doc) ==
         {"version", "k", "s", "error", "coefficients", "dual"}, "keys")
    need(doc["version"] == VERSION and type(doc["k"]) is int and doc["k"] == k
         and type(doc["s"]) is int and doc["s"] == s and fraction(doc["error"]) == delta,
         "request mismatch")
    m = k + s
    c = doc["coefficients"]
    need(type(c) is list and len(c) == m + 1, "weight count")
    c = list(map(fraction, c))
    expected = (target(k) if other is None else request(other, k)) + [0] * s
    leaves = check_interval([v - r for v, r in zip(c, expected)], Q(delta))
    upper = sum(map(abs, c), Q(0))
    nodes = doc["dual"]
    need(type(nodes) is list and len(nodes) <= 2 * (m + 1), "dual size")
    moments, lower = [Q(0)] * (m + 1), Q(0)
    prev = Q(-1)
    for pair in nodes:
        need(type(pair) is list and len(pair) == 2, "dual record")
        y, w = map(fraction, pair)
        need(0 <= y <= 1 and prev < y and w != 0 and y.denominator.bit_length() <= 256,
             "dual point or order")
        at_y = value(k, y) if other is None else sum(x * y**j for j, x in enumerate(expected))
        lower += w * at_y - delta * abs(w)
        prev = y
        for j in range(m + 1):
            moments[j] += w
            w *= y
    need(max(map(abs, moments)) <= 1, "infeasible dual moment")
    lower = max(lower, abs(expected[0]) - delta, abs(sum(expected)) - delta, 0)
    need(lower <= upper, "inconsistent bounds")
    if gap is not None:
        need(upper - lower <= gap * lower, "insufficient relative precision")
    return Q(lower), upper, leaves


def display(x, places=10, up=False):
    n = x.numerator * 10**places
    a, b = divmod(n, x.denominator)
    q, r = divmod(a + int(up and b > 0), 10**places)
    return str(q) + "." + str(r).zfill(places)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("certificate")
    p.add_argument("--k", type=int, required=True)
    p.add_argument("--spares", type=int, required=True)
    p.add_argument("--error", type=argument, required=True)
    p.add_argument("--relative", type=argument)
    p.add_argument("--target", help="file containing coefficients in x squared")
    args = p.parse_args()
    lo, hi, leaves = verify(read(args.certificate), args.k, args.spares, args.error,
                            args.relative, coefficients(args.target, args.k))
    print("Certified optimal weight between", display(lo), "and", display(hi, up=True))
    print("Covered [0,1] in x squared with", leaves, "Bernstein subintervals")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RecursionError) as exc:
        raise SystemExit(str(exc)) from exc
