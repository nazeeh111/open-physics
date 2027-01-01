"""Allocate rational root data by sorted rows and certify all uniform norms.

Input {"k": 3, "roots": [[a, b_squared, count], ...]}. Coordinates are
integers or exact rational strings, with b_squared >= 0. The total degree
must be a positive multiple of k. Each factor is represented by its counts
in input order. Actual roots are a+i*sqrt(b_squared) up to conjugation.

Example: python3 -BSO software/balance.py cases/slopes.json
Check the resulting certificate separately with check_balance.py.
"""

import argparse
import heapq
import json
import re
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

from witness import require, unambiguous


def rational(value):
    if type(value) is int:
        return F(value)
    require(
        type(value) is str and re.fullmatch(r"-?(0|[1-9][0-9]*)(/[1-9][0-9]*)?", value),
        "coordinate must be an integer or a rational string",
    )
    return F(value)


def parse(data):
    require(type(data) is dict and set(data) == {"k", "roots"}, "expected k and roots")
    k = data["k"]
    require(type(k) is int and k >= 2, "need k >= 2")
    require(type(data["roots"]) is list, "roots must be a list")
    roots, counts = [], []
    for item in data["roots"]:
        require(type(item) is list and len(item) == 3, "bad root triple")
        x, y, n = item
        a, b = rational(x), rational(y)
        require(b >= 0 and type(n) is int and n > 0, "invalid root or multiplicity")
        roots.append((a, b))
        counts.append(n)
    require(sum(counts) >= k and sum(counts) % k == 0, "degree must be divisible by k")
    return k, roots, counts


def allocate(k, roots, counts):
    """Compressed LD assignment. Complete identical rows take one update."""
    scores = []
    for i, (a, b) in enumerate(roots):
        r2 = a * a + b
        nearby = r2 <= 144
        w = F(0) if nearby else -a / (r2 + abs(a))
        scores.append((-w, not nearby, i))
    answer = [[0] * len(counts) for _ in range(k)]
    sums = [F()] * k
    tail = []

    def place():
        order = sorted(range(k), key=sums.__getitem__)
        for j, (score, index) in zip(order, tail):
            answer[j][index] += 1
            sums[j] += score
        tail.clear()

    for minus_w, _, index in sorted(scores):
        remaining = counts[index]
        if tail:
            take = min(remaining, k - len(tail))
            tail.extend([(-minus_w, index)] * take)
            remaining -= take
            if len(tail) == k:
                place()
        rows, left = divmod(remaining, k)
        if rows:
            # Common increments never affect the ordering.
            for row in answer:
                row[index] += rows
        tail.extend([(-minus_w, index)] * left)
    require(not tail, "partial row")
    return answer


def logmantissa(p, q, bits):
    """Bounds in units of 2**(-bits) for log(p/q), q <= p <= 2q."""
    require(q <= p <= 2 * q, "mantissa")
    if p == q:
        return 0, 0
    a, b = p - q, p + q
    # log(p/q) = 2 atanh(a/b). Each recurrence truncation is <1
    # and contracts by <=1/9. Each term therefore loses <4 units.
    power = (a << bits) // b
    steps = (bits + 2) // 3
    t = 0
    for i in range(steps):
        t += 2 * power // (2 * i + 1)
        power = power * (a * a) // (b * b)
    return t, t + 4 * steps + 1


@lru_cache(maxsize=32768)
def loginterval(x, bits):
    a, b = x.numerator, x.denominator
    e = a.bit_length() - b.bit_length()
    if e < 0:
        a <<= -e
    else:
        b <<= e
    if a < b:
        a *= 2
        e -= 1
    lo, hi = logmantissa(a, b, bits)
    l2, u2 = logmantissa(2, 1, bits)
    return lo + min(e * l2, e * u2), hi + max(e * l2, e * u2)


def norm_certificate(roots, counts, bits, limit):
    # Work with log of the squared monic modulus to avoid half coefficients.
    active = [(a, b, m) for (a, b), m in zip(roots, counts) if m]
    work = bits + sum(counts).bit_length() + 48
    unit = 1 << (work + 1 - bits)
    best, where = None, None

    def evaluate(x):
        nonlocal best, where
        lower = 0
        for a, b, m in active:
            v = (x - a) ** 2 + b
            if not v:
                return
            lower += m * loginterval(v, work)[0]
        if best is None or best < lower:
            best, where = lower, x

    def interval(left, right, depth):
        nonlocal best, where
        mid, radius = (left + right) / 2, (right - left) / 2
        # Choose one expansion point per root. log(y/t) <= y/t-1
        # majorizes each log by a convex quadratic. Its sum peaks at an end.
        lower = upper = 0
        dx = F()
        curvature = F()
        hit = False
        for a, b, m in active:
            v = (mid - a) ** 2 + b
            if not v:
                hit = True
                upper += m * loginterval(radius**2, work)[1]
                continue
            lo, hi = loginterval(v, work)
            lower += lo * m
            upper += hi * m
            dx += 2 * m * (mid - a) / v
            curvature += m / v
        if not hit and (best is None or best < lower):
            best, where = lower, mid
        add = (abs(dx) * radius + curvature * radius**2) * (1 << work)
        upper -= (-add) // 1
        return -upper, left, right, depth

    evaluate(F(-1))
    evaluate(F(1))
    heap = [interval(F(-1), F(1), 0)]
    if best is None:
        # More distinct real test points than the number of supplied roots.
        d = len(active)
        for i in range(1, d + 1):
            evaluate(F(2 * i, d + 1) - 1)
            if best is not None:
                break
    require(best is not None, "no nonzero sample")
    while -heap[0][0] - best > unit:
        require(len(heap) < limit, "enclosure incomplete, increase --limit")
        _, a, b, d = heapq.heappop(heap)
        mid = (a + b) / 2
        heapq.heappush(heap, interval(a, mid, d + 1))
        heapq.heappush(heap, interval(mid, b, d + 1))
    return {
        "at": str(where),
        "bounds": [best // unit - 1, -(heap[0][0] // unit) + 1],
        "depths": [v[3] for v in sorted(heap, key=lambda v: v[1])],
    }


def certify(k, roots, counts, allocation, limit=4096):
    bits = 48 + k.bit_length() + 4
    proofs = []
    common = {}
    indices = []
    for row in [counts, *allocation]:
        key = tuple(row)
        if key not in common:
            common[key] = len(proofs)
            proofs.append(norm_certificate(roots, row, bits, limit))
        indices.append(common[key])
    bounds = [proofs[t]["bounds"] for t in indices]
    low = sum(b[0] for b in bounds[1:]) - bounds[0][1]
    high = sum(b[1] for b in bounds[1:]) - bounds[0][0]
    return {
        "k": k,
        "q": sum(counts) // k,
        "allocation": allocation,
        "log_bits": bits,
        "log_cost": [max(0, low), high],
        "norm_indices": indices,
        "norms": proofs,
    }


def solve(data, limit=4096):
    k, roots, counts = parse(data)
    allocation = allocate(k, roots, counts)
    return certify(k, roots, counts, allocation, limit)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--limit", type=int, default=4096, help="intervals per norm")
    args = parser.parse_args()
    try:
        data = json.loads(
            args.input.read_text(encoding="utf-8"), object_pairs_hook=unambiguous
        )
        require(args.limit >= 1, "positive limit required")
        cert = solve(data, args.limit)
        print(json.dumps(cert, separators=(",", ":"), sort_keys=True))
    except (ValueError, OSError, ArithmeticError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
