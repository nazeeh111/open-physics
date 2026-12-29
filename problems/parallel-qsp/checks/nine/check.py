"""A standalone test of the nine-root transition using integer products.

No optimizer, projection, log estimates, numerical root solver, or input
other than the statement and finite response is used.
"""

import json
import sys
from fractions import Fraction as Q
from functools import lru_cache
from itertools import pairwise, product
from math import prod
from pathlib import Path

BITS = 100
UNIT = 1 << BITS
CLAIM = (
    "Among the 630 restricted splits at order nine, the alternating one wins up to odd "
    "power 2983 and the second specified list wins from 2985 onward, subject to the "
    "bounds on adjacent sums in the article."
)
A = (1, -1, 1, -1, 1, -1, 1, -1, 1)
B = (-1, 3, -3, 3, -3, 3, -3, 3, -1)


def need(test, issue):
    if not test:
        raise ValueError(issue)


def points(cert):
    c, grid = cert["root_centers"], cert["extrema"]
    need(len(c) == 9 and len(grid) == 10, "node count")
    need(all(type(u) is int for u in c + grid), "integer center")
    need(grid[0] == UNIT and grid[-1] == -UNIT, "outer extrema")
    for l, z, r in zip(grid, c, grid[1:]):
        need(l > z + 2 > r + 4, "interlacing")

    def value(x, derivative):
        # T9 and U8 in homogeneous integer coordinates.
        u, v = 1, (2 if derivative else 1) * x
        for _ in range(7 if derivative else 8):
            u, v = v, 2 * x * v - UNIT**2 * u
        return v

    for derivative, arr in [(False, c), (True, grid[1:-1])]:
        for j in arr:
            need(
                value(j - 1, derivative) * value(j + 1, derivative) < 0, "root bracket"
            )
    return tuple(c), tuple(grid)


def restricted():
    """Only the even-index choices at the ends and adjacent sums matter."""
    for start in (-1, 1):
        for code in product((-2, 0, 2), repeat=7):
            s = [start]
            for t in code:
                s.append(t - s[-1])
            s.append(1 - sum(s))
            if abs(s[-1]) == 1 and abs(s[-1] + s[-2]) <= 2 and s <= s[::-1]:
                yield tuple(s)


def grid_price(c, grid, word):
    """Lower bound on K²: largest amplitude ratio over smallest ratio."""
    lower, upper = [], []
    for x in grid:
        u = v = w = z = 1
        for center, e in zip(c, word):
            a, b = abs(x - center) - 2, abs(x - center) + 2
            if e > 0:
                u *= a**e
                w *= b**e
            else:
                v *= b ** (-e)
                z *= a ** (-e)
        lower.append((u, v))
        upper.append((w, z))
    x, y = lower[0]
    for a, b in lower[1:]:
        if a * y > x * b:
            x, y = a, b
    l, r = upper[0]
    for a, b in upper[1:]:
        if a * r < l * b:
            l, r = a, b
    # The common power of UNIT cancels.
    return Q(x * r, y * l)


def narrow(m, k, up):
    """Round m*2^k to 140 significant binary digits in the given direction."""
    shift = max(0, m.bit_length() - 140)
    return ((m + ((1 << shift) - 1 if up else 0)) >> shift, k + shift)


def multiply(a, b, up):
    return narrow(a[0] * b[0], a[1] + b[1], up)


def powering(m, e, up):
    total, x = (1, 0), (m, -BITS)
    while e:
        if e & 1:
            total = multiply(total, x, up)
        e >>= 1
        if e:
            x = multiply(x, x, up)
    return total


def critical(data):
    """One interior maximizer per gap, using the integer centers as roots."""
    for (l, _), (r, _) in pairwise(data):
        a, b = l, r
        while b > a + 1:
            x = (a + b) // 2
            # Exact sign of sum e/(x-z) by a common product denominator.
            den = prod(x - z for z, _ in data)
            val = sum(e * (den // (x - z)) for z, e in data)
            if val * den > 0:
                a = x
            else:
                b = x
        need(l + 4 < a < r - 4, "critical point too close")
        yield a


def peak_bound(data, up):
    values = []
    for x in (-UNIT, *critical(data), UNIT):
        total = (1, 0)
        for z, e in data:
            # For true roots within one unit, the critical point moves
            # by at most one unit by monotonicity in all the roots.
            # Bisection adds one more unit to the position uncertainty.
            distance = abs(x - z) + (3 if up else -1)
            need(distance > 0, "positive distance")
            total = multiply(total, powering(distance, e, up), up)
        a, b = total
        values.append(Q(a << max(b, 0), 1 << max(-b, 0)))
    return max(values)


@lru_cache(maxsize=500)
def cost(c, p, s, up):
    need(type(p) is int and p >= max(map(abs, s)) and p % 2 == 1, "infeasible power")
    v = Q(1 << (8 * p))
    for sign in (1, -1):
        data = sorted((z, (p + sign * w) // 2) for w, z in zip(s, c) if p + sign * w)
        v *= peak_bound(data, up)
    return v


def verify(request):
    need(request["objective"] == Path(__file__).with_name("objective.md").read_text(), "objective")
    answer = request["response"]
    need(answer["claim"] == CLAIM, "claim")
    cert = answer["certificate"]
    need(all(type(x) is int for x in cert["first"] + cert["second"]), "split entries")
    need(tuple(cert["first"]) == A and tuple(cert["second"]) == B, "split")
    need(type(cert["switch"]) is int and cert["switch"] == 2985, "switch")
    c, grid = points(cert)
    words = list(restricted())
    need(len(words) == len(set(words)) == 630 and {A, B} <= set(words), "coverage")
    for w in words:
        if w in (A, B):
            continue
        h = max(map(abs, w))
        # The allowed incumbent ceilings are 5, 4 and 3.8.
        cap = Q(5) if h == 1 else Q(4) if h <= 3 else Q(19, 5)
        need(grid_price(c, grid, w) > cap**2, "competitor survives")
    need(cost(c, 1, A, True) < 5, "power one")
    need(cost(c, 3, A, True) < min(4, cost(c, 3, B, False)), "power three")
    need(cost(c, 5, A, True) < Q(19, 5), "power five")
    start = 5
    for i, j in cert["cover"]:
        need(
            type(i) is int
            and type(j) is int
            and i == start
            and i <= j <= 20001
            and j % 2,
            "cover",
        )
        need(not (i < 2985 <= j), "interval crosses transition")
        w, z = (A, B) if i < 2985 else (B, A)
        need(cost(c, i, w, True) < cost(c, j, z, False), "endpoint comparison")
        start = j + 2
    need(
        start > 2985 and cost(c, start, B, True) ** 2 < grid_price(c, grid, A),
        "infinite tail",
    )
    return {
        "status": "verified",
        "verified_claim": CLAIM,
        "detail": f"Checked 630 representatives, all continuous gaps for the {len(cert['cover'])} intervals and the tail starting at {start}. The adjacent-sum restriction and monotonicity in each list are proved in the paper.",
    }


if __name__ == "__main__":
    try:
        print(json.dumps(verify(json.load(sys.stdin))))
    except (ValueError, TypeError, KeyError, ArithmeticError, OSError) as exc:
        print(json.dumps({"status": "unresolved", "detail": str(exc)}))
