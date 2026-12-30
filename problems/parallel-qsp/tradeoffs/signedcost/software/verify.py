"""Check a signed linear-square certificate with exact rational arithmetic.

The checker has no solver imports. Its dual lower bound applies to the
specified affine response and to the restricted words. Separate lower
bounds for the full signed model are reported explicitly.
"""

import itertools
from argparse import ArgumentParser
from fractions import Fraction as F
from json import loads
from math import gcd, isqrt, lcm
from pathlib import Path
from re import fullmatch

VERSION = "signed-linear-v1"
GAP = F(1, 2**40)


def need(test, reason):
    if not test:
        raise ValueError(reason)


def keys(data, expected):
    need(type(data) is dict and set(data) == set(expected.split()), "unexpected keys")


def pairs(items):
    data = {}
    for name, value in items:
        need(name not in data, "duplicate key")
        data[name] = value
    return data


def invalid_number(value):
    raise ValueError("use canonical fractions in strings")


def read(path):
    with Path(path).open("rb") as fp:
        raw = fp.read(4_000_001)
    need(len(raw) <= 4_000_000, "file too large")
    return loads(
        raw.decode("ascii"),
        object_pairs_hook=pairs,
        parse_float=invalid_number,
        parse_constant=invalid_number,
    )


def number(text, bits=8192):
    need(type(text) is str and 0 < len(text) <= 5200, "expected a fraction string")
    need(fullmatch(r"-?[0-9]+(?:/[0-9]+)?", text), "bad fraction syntax")
    value = F(text)
    need(str(value) == text, "fraction is not canonical")
    need(
        max(value.numerator.bit_length(), value.denominator.bit_length()) <= bits,
        "fraction too large",
    )
    return value


# Polynomials are coefficient lists in ascending order.
def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def primitive(a):
    a = trim([F(x) for x in a])
    if not a:
        return []
    den = lcm(*(x.denominator for x in a))
    b = [int(x * den) for x in a]
    div = gcd(*b)
    return [x // div for x in b]


def differentiate(a):
    return [j * a[j] for j in range(1, len(a))]


def divide(a, b):
    need(b and b[-1], "invalid polynomial divisor")
    rem = a.copy()
    q = [0] * max(0, len(a) - len(b) + 1)
    while len(rem) >= len(b):
        shift = len(rem) - len(b)
        t = F(rem[-1], b[-1])
        q[shift] = t
        for j, x in enumerate(b):
            rem[j + shift] -= t * x
        trim(rem)
    return primitive(q), primitive(rem)


def quotient(a, b):
    q, r = divide(a, b)
    need(not r, "expected exact polynomial division")
    return q


def poly_gcd(a, b):
    while b:
        a, b = b, divide(a, b)[1]
    return a


def evaluate(a, x):
    value = 0
    for c in reversed(a):
        value = value * x + c
    return value


def root_count(simple, interval):
    """Count distinct roots of a square-free polynomial in R or (-1,1)."""
    if interval:
        for x in (-1, 1):
            if not evaluate(simple, x):
                simple = quotient(simple, [-x, 1])
    if len(simple) < 2:
        return 0
    a, b = simple, differentiate(simple)
    signs = [[], []]
    while a:
        if interval:
            ends = [evaluate(a, -1), evaluate(a, 1)]
        else:
            ends = [a[-1] * (-1) ** (len(a) - 1), a[-1]]
        for row, value in zip(signs, ends):
            if value:
                row.append(value > 0)
        if not b:
            break
        a, b = b, [-x for x in divide(a, b)[1]]
    changes = [sum(x != y for x, y in itertools.pairwise(row)) for row in signs]
    return changes[0] - changes[1]


def nonnegative(poly, interval):
    """Check the sign and return whether zero occurs on the given domain."""
    p = primitive(poly)
    if not p:
        return True
    if interval:
        value = next(
            evaluate(p, F(j, len(p) + 1))
            for j in range(len(p))
            if evaluate(p, F(j, len(p) + 1))
        )
        need(value > 0, "negative interval value")
        need(min(evaluate(p, -1), evaluate(p, 1)) >= 0, "negative endpoint")
    else:
        need(len(p) % 2 == 1 and p[-1] > 0, "negative outer sign")
    repeated = poly_gcd(p, differentiate(p))
    simple = quotient(p, repeated)
    has_root = bool(root_count(simple, interval))
    if interval:
        has_root |= not evaluate(p, -1) or not evaluate(p, 1)
    multiplicity = 1
    while len(simple) > 1:
        shared = poly_gcd(simple, repeated)
        exact = quotient(simple, shared)
        if multiplicity % 2:
            need(root_count(exact, interval) == 0, "odd multiplicity sign change")
        simple = shared
        repeated = quotient(repeated, shared)
        multiplicity += 1
    return has_root


def target(request):
    keys(request, "coefficients error")
    a = request["coefficients"]
    need(type(a) is list and 5 <= len(a) <= 129 and len(a) % 2 == 1, "invalid degree")
    r = [number(t, 512) for t in a]
    delta = number(request["error"], 512)
    need(0 <= delta <= 1, "error outside [0,1]")
    need(r[-1] > 0, "require positive leading coefficient")
    nonnegative(r, False)
    need(nonnegative([1 - r[0]] + [-v for v in r[1:]], True), "target norm below one")
    return r, delta


def evaluate_i(p):
    a = sum(x * (-1) ** (i // 2) for i, x in enumerate(p) if i % 2 == 0)
    b = sum(x * (-1) ** (i // 2) for i, x in enumerate(p) if i % 2 == 1)
    return a, b


def root_lower(q):
    num = isqrt(q.numerator)
    den = isqrt(q.denominator)
    if num * num == q.numerator and den * den == q.denominator:
        return F(num, den)
    return F(isqrt((q.numerator << 192) // q.denominator), 1 << 96)


def check(doc, expected=None):
    keys(doc, "scheme request terms dual")
    need(doc["scheme"] == VERSION, "unknown certificate scheme")
    if expected is not None:
        need(expected == doc["request"], "wrong request")
    r, delta = target(doc["request"])
    k = (len(r) - 1) // 2
    s = [F(0)] * len(r)
    rows = doc["terms"]
    need(type(rows) is list and len(rows) <= 4 * k, "invalid term list")
    upper = F(0)
    for row in rows:
        need(type(row) is list and len(row) == 4, "bad term")
        m = row[0]
        need(type(m) is int and 1 <= m <= k, "invalid block")
        weight, a, b = map(number, row[1:])
        need(weight and abs(a) + abs(b) == 1, "zero weight or unnormalized word")
        s[2 * m - 2] += weight * b * b
        s[2 * m - 1] += 2 * weight * a * b
        s[2 * m] += weight * a * a
        upper += abs(weight)
    # Full polynomial identity. The interval error follows from 0 <= R <= 1.
    if delta < F(1, 2):
        goal = [(1 - 2 * delta) * v for v in r]
        goal[0] += delta
    else:
        goal = [1 - delta] + [0] * (2 * k)
    need(s == goal, "response identity failed")
    dual = doc["dual"]
    need(type(dual) is list and len(dual) == len(r), "wrong dual length")
    y = [number(t) for t in dual]
    need(all(abs(x) <= 1 for x in y[::2]), "dual diagonal out of range")
    for j in range(1, 2 * k, 2):
        extra = max(0, abs(y[j]) - 1)
        for sign in (1, -1):
            need(
                extra * extra <= (1 + sign * y[j - 1]) * (1 + sign * y[j + 1]),
                "dual quadratic test failed",
            )
    lower = sum(a * b for a, b in zip(s, y))
    need(0 <= lower <= upper <= (1 + GAP) * lower, "restricted gap exceeds contract")
    z, w = evaluate_i(s)
    response_full = max(sum(map(abs, s)), abs(w) + root_lower(z * z + w * w))
    need(response_full <= upper, "inconsistent exact-response lower bound")
    a0, a1 = 1, 3
    for j in range(1, k):
        a0, a1 = a1, 6 * a1 - a0
    parity = (-1) ** k
    real = evaluate_i(r)[0]
    band_full = max(
        1 - delta,
        abs(real) - delta * a1,
        abs(parity * real + (1 - parity) * r[0]) - delta * (a1 - (1 - parity)),
    )
    if delta == 0:
        band_full = max(response_full, band_full)
    worst = (
        delta + (1 - 2 * delta) * ((a1 + parity) // 2) if delta < F(1, 2) else 1 - delta
    )
    lower = max(lower, response_full, band_full)
    need(lower <= min(upper, worst), "inconsistent global bounds")
    return {
        "width": k,
        "error": delta,
        "terms": len(rows),
        "lower": lower,
        "upper": upper,
        "exact_full": response_full,
        "band_full": band_full,
        "worst": worst,
    }


def display(q, up=False):
    d = 10**12
    t = (q.numerator * d + (q.denominator - 1 if up else 0)) // q.denominator
    return f"{t // d}.{t % d:012d}"


def show(result):
    print("Width", result["width"], "error", result["error"], "terms", result["terms"])
    print(
        "Restricted cost for this response",
        f"[{display(result['lower'])}, {display(result['upper'], True)}]",
    )
    print("Full-model lower for this response", display(result["exact_full"]))
    print("Full-model lower over the error band", display(result["band_full"]))
    print("Worst band cost over all targets", display(result["worst"], True))
    print("Target class, continuous norms, polynomial identity and gap verified.")


def main():
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("certificate")
    parser.add_argument("--request", help="also check against this request")
    args = parser.parse_args()
    try:
        want = read(args.request) if args.request is not None else None
        if args.request is not None:
            need(type(want) is dict, "invalid external request")
        show(check(read(args.certificate), want))
    except (ValueError, ArithmeticError, OSError, RecursionError, TypeError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
