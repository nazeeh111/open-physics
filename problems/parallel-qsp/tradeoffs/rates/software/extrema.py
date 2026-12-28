"""Exact bounds for products of powers of squared distances.

All arithmetic is integer or rational, including the sign tests. A degree
2r-1 polynomial controls the derivative even for large multiplicities.
"""

import json
from fractions import Fraction as Q
from math import comb, factorial, lcm, prod
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def natural(v, minimum=0):
    require(type(v) is int and v >= minimum, "expected integer >= " + str(minimum))
    return v


def rational(v):
    require(type(v) in (int, str), "quote nonintegral rationals")
    return Q(v)


def load(path):
    def unique(items):
        d = dict(items)
        require(len(d) == len(items), "duplicate key")
        return d

    return json.loads(Path(path).read_text(), object_pairs_hook=unique)


def canonical(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":"), allow_nan=False)


def save(path, payload):
    buf = canonical(payload) + "\n"
    with Path(path).open("x") as file:
        file.write(buf)


def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def controls(f, left, right):
    """Integer Bernstein coefficients up to a common positive multiplier."""
    n = len(f) - 1
    dif = right - left
    scale = lcm(*(v.denominator for v in f))
    power = [
        sum(int(scale * f[j]) * comb(j, i) * left ** (j - i) for j in range(i, n + 1))
        * dif**i
        for i in range(n + 1)
    ]
    return tuple(
        sum(power[i] * comb(j, i) * (factorial(n) // comb(n, i)) for i in range(j + 1))
        for j in range(n + 1)
    )


def halves(c):
    left, right = [], []
    while c:
        left.append(c[0] << (len(c) - 1))
        right.append(c[-1] << (len(c) - 1))
        c = tuple(x + y for x, y in zip(c, c[1:]))
    return tuple(left), tuple(reversed(right))


def bound(sites, weights, depth, left=-1, right=1):
    """Enclose the continuous maximum of prod_i ((x-a_i)^2+b_i^2)^weights_i.

    The interval endpoints are integers. A negative exponent requires a
    positive distance throughout the interval. Positive powers may vanish.
    """
    require(
        len(sites) == len(weights) and all(type(i) is int for i in weights),
        "invalid multiplicities",
    )
    require(type(left) is int and type(right) is int and left < right, "interval")
    natural(depth)
    terms = {}
    for (a, b), e in zip(sites, weights, strict=True):
        z = Q(a), abs(Q(b))
        terms[z] = terms.get(z, 0) + e
    den, numer = [Q(1)], [Q(0)]
    data = []
    for (a, b), e in terms.items():
        if not e:
            continue
        require(e > 0 or b or not left <= a <= right, "pole on interval")
        poly = [a * a + b * b, -2 * a, Q(1)]
        # Append a term to the rational logarithmic derivative. An
        # unreduced numerator has degree at most twice the site count - 1.
        t = multiply(numer, poly)
        addend = multiply(den, [-2 * e * a, 2 * e])
        # Opposite exponents can cancel the leading terms of the
        # partial numerator. Retain space for the full new addend.
        t.extend([0] * max(0, len(addend) - len(t)))
        for j, x in enumerate(addend):
            t[j] += x
        den = multiply(den, poly)
        while len(t) > 1 and t[-1] == 0:
            t.pop()
        numer = t
        data.append((a, b, e))

    def values(x):
        return tuple((x - a) ** 2 + b * b for a, b, _ in data)

    def evaluate(v):
        return prod((d**e for d, (_, _, e) in zip(v, data)), start=Q(1))

    v, w = values(left), values(right)
    low = max(evaluate(v), evaluate(w))
    hi = low
    todo = [(Q(left), Q(right), v, w, controls(numer, left, right), depth)]
    while todo:
        x, y, vx, vy, c, d = todo.pop()
        if min(c) >= 0 or max(c) <= 0:
            continue  # both endpoints were already tested
        if not d:
            # Convex quadratics maximize at an endpoint. Their minimum is
            # at the projection of the real part, possibly an interior point.
            top = Q(1)
            for u, v, (a, b, m) in zip(vx, vy, data):
                val = max(u, v) if m > 0 else b * b if x <= a <= y else min(u, v)
                top *= val**m
            hi = max(hi, top)
            continue
        mid = (x + y) / 2
        vm = values(mid)
        low = max(low, evaluate(vm))
        l, r = halves(c)
        todo.extend(((x, mid, vx, vm, l, d - 1), (mid, y, vm, vy, r, d - 1)))
    return low, max(low, hi)


def enclosure(bounds, bits):
    l, h = bounds
    require(0 < l <= h, "need more subdivision")
    base = 1 << natural(bits)
    return [int(l * base), -int((-h * base) // 1)]


def print_bounds(pair, bits, digits=10):
    base = 1 << bits
    scale = 10**digits

    def fmt(num):
        return str(num // scale) + "." + str(num % scale).zfill(digits)

    return [fmt(pair[0] * scale // base), fmt(-(-pair[1] * scale // base))]
