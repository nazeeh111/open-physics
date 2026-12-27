"""Check a two-slot polynomial certificate using only Python integers and rationals.

The input consists of three or four rational root objects, one per
conjugate pair or double real root. This defines a normalized target.
An exact plan uses those same objects. A changed plan supplies a rational
response and isolating disks, checked independently of the proposal.
"""

import json
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from heapq import heappop, heappush
from math import comb, lcm
from pathlib import Path


def demand(ok, reason):
    if not ok:
        raise ValueError(reason)


def load(file):
    def unpack(rows):
        obj = dict(rows)
        demand(len(rows) == len(obj), "duplicate key")
        return obj

    def fail(v):
        raise ValueError("write rationals as strings: " + v)

    return json.loads(
        Path(file).read_text(encoding="utf8"),
        object_pairs_hook=unpack,
        parse_float=fail,
        parse_constant=fail,
    )


def rational(x):
    demand(type(x) in (str, int, Q), "rational input needed")
    return Q(x)


def multiply(p, q):
    a = [Q(0)] * (len(p) + len(q) - 1)
    for j, x in enumerate(p):
        for k, y in enumerate(q):
            a[j + k] += x * y
    return a


def polynomial(roots):
    result = [Q(1)]
    for x, y in roots:
        result = multiply(result, [x * x + y * y, -2 * x, Q(1)])
    return tuple(result)


def instance(data):
    demand(type(data) is dict and set(data) == {"objects", "tolerance"}, "input fields")
    raw = data["objects"]
    demand(type(raw) is list and len(raw) in (3, 4), "three or four objects")
    roots = []
    for pair in raw:
        demand(type(pair) is list and len(pair) == 2, "root pair")
        x, y = map(rational, pair)
        demand(y >= 0, "negative imaginary part")
        roots.append((x, y))
    eta = rational(data["tolerance"])
    demand(0 <= eta < 1, "tolerance")
    return tuple(roots), eta


def accuracy(eta):
    return 100 if not eta else max(100, (1 // eta).bit_length() + 38)


def controls(p):
    # Bernstein coefficients on [-1,1] from the powers of t in p(2t-1).
    n = len(p) - 1
    den = lcm(*(q.denominator for q in p))
    a = [int(q * den) for q in p]
    powers = [
        (1 << j) * sum(comb(i, j) * (-1) ** (i - j) * a[i] for i in range(j, n + 1))
        for j in range(n + 1)
    ]
    fac = lcm(*(comb(n, j) for j in range(n + 1)))
    b = tuple(
        sum(comb(i, j) * (fac // comb(n, j)) * powers[j] for j in range(i + 1))
        for i in range(n + 1)
    )
    return b, den * fac


def halves(b):
    left, right = [], []
    while b:
        left.append(b[0] << (len(b) - 1))
        right.append(b[-1] << (len(b) - 1))
        b = tuple(u + v for u, v in zip(b, b[1:]))
    return tuple(left), tuple(right[::-1])


@lru_cache(maxsize=2048)
def norm(p, bits):
    """Continuous sup norm. Endpoint samples and Bernstein hulls use integers."""
    b, den = controls(p)
    upper = max(map(abs, b))
    lo = max(abs(b[0]), abs(b[-1]))
    if not upper:
        return Q(0), Q(0)
    # At depth j the common denominator is den * 2^(n*j).
    n = len(b) - 1
    cutoff = bits + 20
    fixed = n * cutoff
    heap = [(-(upper << fixed), 0, b)]
    lo <<= fixed
    while -heap[0][0] > lo + (lo >> bits):
        _, depth, b = heappop(heap)
        depth += 1
        demand(depth <= cutoff, "subdivision depth")
        shift = fixed - n * depth
        for c in halves(b):
            hi = max(map(abs, c)) << shift
            lo = max(lo, max(abs(c[0]), abs(c[-1])) << shift)
            heappush(heap, (-hi, depth, c))
    return Q(lo, den << fixed), Q(-heap[0][0], den << fixed)


def certified_roots(p, disks):
    """A linear Taylor term dominates the other terms on each boundary."""
    demand(type(disks) is list and len(p) == 2 * len(disks) + 1, "disk count")
    roots = []
    for disk in disks:
        demand(type(disk) is list and len(disk) == 3, "disk")
        x, y, r = map(rational, disk)
        demand(y > r > 0, "disk crosses the real axis")
        for a, b, s in roots:
            demand((x - a) ** 2 + (y - b) ** 2 > (r + s) ** 2, "disk intersection")
        coeff = [(p[-1], Q(0))]
        for z in reversed(p[:-1]):
            out = [(a * x - b * y, b * x + a * y) for a, b in coeff] + [(Q(0), Q(0))]
            out[0] = out[0][0] + z, out[0][1]
            for j, (a, b) in enumerate(coeff):
                c, d = out[j + 1]
                out[j + 1] = a + c, b + d
            coeff = out
        error = sum((abs(a) + abs(b)) * r**j for j, (a, b) in enumerate(coeff) if j != 1)
        demand(max(map(abs, coeff[1])) * r > error, "unisolated root")
        roots.append((x, y, r))
    return roots


def compare(target, bounds, response, eta):
    n = len(response)
    demand(n == 9 or n == 7, "response degree")
    demand(response[-1] > 0, "leading coefficient")
    demand(eta > 0, "no redesign allowed")
    gap = []
    for t in bounds:
        err = tuple(
            (response[i] if i < n else 0) - (target[i] / t if i < len(target) else 0)
            for i in range(max(n, len(target)))
        )
        gap.append(norm(err, accuracy(eta))[1])
    # For a fixed x, absolute error is convex in the reciprocal normalizer.
    demand(max(gap) <= eta, "excess uniform error")
    return max(gap)


def layouts(n):
    for j in range(1, n):
        yield (0, j), tuple(i for i in range(1, n) if i != j)
    if n == 3:
        yield (0,), (1, 2)


def all_costs(roots, scale, bits):
    """Intersections are not treated as ties. Bounds are for squared costs."""

    def block(ids):
        data = [roots[i] for i in ids]
        lo, hi = norm(polynomial([(x, y) for x, y, _ in data]), bits)
        base = wide = Q(1)
        for x, y, r in data:
            b = (1 + abs(x)) ** 2 + y * y
            base *= b
            wide *= b + 2 * r * (1 + abs(x) + abs(y)) + 2 * r * r
        delta = wide - base
        return max(Q(0), lo - delta), hi + delta

    costs = []
    for left, right in layouts(len(roots)):
        a, b = block(left), block(right)
        costs.append(tuple(a[i] * b[i] * scale[i] for i in (0, 1)))
    demand(len(costs) == 3 and all(0 < x <= y for x, y in costs), "cost enclosure")
    return costs


def assess(data, proof):
    roots, eta = instance(data)
    target = polynomial(roots)
    l, h = norm(target, accuracy(eta))
    demand(0 < l <= h, "normalization")
    demand(type(proof) is dict, "certificate")
    if proof.get("kind") == "exact":
        demand(set(proof) == {"kind", "choice"}, "exact fields")
        objects = [(*r, Q(0)) for r in roots]
        bias = Q(0)
        coef = 1 / h, 1 / l
    else:
        demand(
            proof.get("kind") == "changed"
            and set(proof) == {"kind", "choice", "response", "disks"},
            "response fields",
        )
        demand(type(proof["response"]) is list, "missing coefficients")
        p = tuple(map(rational, proof["response"]))
        bias = compare(target, (l, h), p, eta)
        objects = certified_roots(p, proof["disks"])
        coef = p[-1], p[-1]
    return objects, coef, bias, all_costs(objects, coef, 80)


def verify(data, proof):
    objects, coef, bias, costs = assess(data, proof)
    c = proof["choice"]
    demand(type(c) is int and 0 <= c < 3, "assignment index")
    lower = min(t[0] for t in costs)
    high = min(t[1] for t in costs)
    demand(costs[c][1] == high, "more expensive certified upper bound")
    demand(high <= lower * (1 + Q(1, 1 << 60)), "wide optimum interval")
    strict = all(i == c or high < x for i, (x, _) in enumerate(costs))
    return dict(
        multiplier_lower=lower,
        multiplier_upper=high,
        pairing=list(layouts(len(objects)))[c],
        bias_upper=bias,
        strict=strict,
        algebraic_scale_squared=coef,
        certified_for=proof["kind"],
        all_costs=costs,
    )


def outward(x, upper, places=18):
    if not x:
        return "0"
    if x < Q(1, 10000) or x >= 10**24:
        # Logarithmic estimate for the exponent, then exact correction.
        exponent = (x.numerator.bit_length() - x.denominator.bit_length()) * 30103 // 100000
        power = Q(10) ** exponent
        while power > x:
            power /= 10
            exponent -= 1
        while 10 * power <= x:
            power *= 10
            exponent += 1
        return outward(x / power, upper, 18) + f"e{exponent}"
    n = 10 ** min(places, 60)
    digits = -((-x * n) // 1) if upper else (x * n) // 1
    return f"{digits // n}.{digits % n:0{min(places, 60)}d}"


def report(data, proof):
    r = verify(data, proof)
    return dict(
        object=r["certified_for"],
        multiplier=[
            outward(r[k], k.endswith("upper")) for k in ("multiplier_lower", "multiplier_upper")
        ],
        bias_upper=outward(r["bias_upper"], True, accuracy(instance(data)[1]) * 31 // 100 + 4),
        pairing=r["pairing"],
        strict=r["strict"],
    )


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("input")
    p.add_argument("certificate")
    args = p.parse_args()
    print(json.dumps(report(load(args.input), load(args.certificate)), indent=2))
