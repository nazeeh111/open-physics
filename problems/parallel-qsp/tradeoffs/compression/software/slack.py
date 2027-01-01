"""Two factors with degree cap between ceil(n/2) and n-1.

This uses expanded occurrences. For large compressed lists with equal
degrees use balance.py. The checker does not repeat the subset search.
"""

import argparse
import json
from fractions import Fraction as F
from math import lcm
from pathlib import Path

from balance import norm_certificate
from check_balance import check, integer, interval, load, number, one_norm


def smallest(items):
    """Case m=1 by conditional expectation over permutations."""
    n = len(items)
    unused = list(items)
    sums = [0]
    square = sum(x * x for x, _ in items)
    first = second = 0
    order = []
    while len(unused) > 1:
        h = len(unused) - 1

        def objective(i):
            # h remaining entries after choosing x. Their total is -s.
            # Use 12h times the conditional mean of the squared-difference sum.
            x = unused[i][0]
            s = sums[-1] + x
            variance = h * (square - x * x) - s * s
            q = second + s * s
            p = first + s
            return (
                n * (12 * h * q + 2 * s * s * (h - 1) * (2 * h - 1))
                + (2 * n - h) * (h + 1) * variance
                - 3 * h * (2 * p + (h - 1) * s) ** 2
            )

        i = min(range(len(unused)), key=objective)
        x, group = unused.pop(i)
        square -= x * x
        order.append(group)
        sums.append(sums[-1] + x)
        first += sums[-1]
        second += sums[-1] ** 2
    idx = sorted(range(n), key=sums.__getitem__)
    _, a, b = min((sums[j] - sums[i], i, j) for i, j in zip(idx, idx[1:]))
    return order[min(a, b) : max(a, b)]


def half(items):
    """Case n=2m by conditional expectation over half-subsets."""
    available = list(items)
    choice = []
    current = 0
    total = 0
    square = sum(x * x for x, _ in available)
    need = len(items) // 2
    while need:
        if need == len(available):
            choice.extend(g for _, g in available)
            break
        x, group = available.pop()
        total -= x
        square -= x * x
        r = len(available)

        def expectation(t, count):
            # r^2(r-1) times the expected squared sum, r>=2.
            return (r - 1) * (r * t + count * total) ** 2 + count * (r - count) * (
                r * square - total * total
            )

        if r == 1:
            take = abs(current + x) <= abs(current + total)
        else:
            take = expectation(current + x, need - 1) <= expectation(current, need)
        if take:
            choice.append(group)
            current += x
            need -= 1
    return choice


def find(items, m):
    """Items are integer centered slopes carrying lists of occurrence IDs."""
    n = len(items)
    if m == 1:
        return smallest(items)
    # Merging changes n and the variance but preserves zero total.
    energy = sum(x * x for x, _ in items)
    while n > 2 * m:
        items.sort(key=lambda item: item[0])
        if items[-1][0] > -items[0][0]:
            items = [(-x, g) for x, g in reversed(items)]
        b, p = -items[0][0], items[-1][0]
        if n * p * b < energy:
            break
        merged = (p - b, items[0][1] + items[-1][1])
        items = items[1:-1] + [merged]
        energy -= 2 * p * b
        n -= 1
    if n == 2 * m:
        return half(items)

    def good(selection):
        total = sum(x for x, _ in selection)
        return n * (n - 1) * total * total <= energy * m * m

    def crossing(pool):
        # Connect smallest m entries to largest m by one exchange at a time.
        work = pool[:m]
        if good(work):
            return work
        for old, new in zip(pool[:min(m, len(pool) - m)], pool[max(m, len(pool) - m):]):
            work = work + [new]
            if good(work):
                return work
            work.remove(old)
            if good(work):
                return work
        return []

    answer = crossing(items)
    if answer:
        return [g for _, g in answer]

    order = []
    remaining = list(items)
    t = 0
    while remaining:
        x, group = remaining.pop(0 if t > 0 else -1)
        order.append((x, group))
        t += x
    # Consecutive m-block prefixes must be separated in value.
    anchors = []
    for i in range(n // m):
        anchors.append((sum(x for x, _ in order[:i*m]), i*m))
    anchors.sort()
    for (_, i), (_, j) in zip(anchors, anchors[1:]):
        block = order[min(i, j) : max(i, j)]
        if good(block):
            return [g for _, g in block]
    small = [
        (x, g) for x, g in items
        if x >= 0 or n * (n - 1) * x * x < 4 * energy * m * m
    ]
    check(len(small) >= m, "small count")
    answer = crossing(small)
    if answer:
        return [g for _, g in answer]
    work = [items[0]] + small[-(m - 1):]
    if good(work):
        return [g for _, g in work]
    for pair in reversed(small[:-(m - 1)]):
        if len(work) == n - m:
            break
        work.append(pair)
        if good(work):
            return [g for _, g in work]
    raise ArithmeticError("no witness found")


def subset(values, m):
    n = len(values)
    check(1 <= m <= n // 2, "need 1 <= m <= n/2")
    multiplier = lcm(*(x.denominator for x in values))
    scaled = [int(multiplier * x) for x in values]
    total = sum(scaled)
    xs = [n * x - total for x in scaled]
    blocks = find([(x, [i]) for i, x in enumerate(xs)], m)
    selected = sorted(i for group in blocks for i in group)
    check(m <= len(selected) <= n - m, "degree")
    check(len(set(selected)) == len(selected), "duplicate")
    v = sum(x * x for x in xs)
    check(n * (n - 1) * sum(xs[i] for i in selected) ** 2 <= m * m * v, "discrepancy")
    return selected


def instance(data, cap):
    check(type(data) is dict and set(data) == {"roots", "k"}, "input")
    check(integer(data["k"]) and data["k"] == 2, "two factors only")
    check(type(data["roots"]) is list, "roots")
    roots = []
    for row in data["roots"]:
        check(type(row) is list and len(row) == 3, "root")
        a, b, count = number(row[0]), number(row[1]), row[2]
        check(b >= 0 and integer(count) and count > 0, "root data")
        roots.append((a, b, count))
    n = sum(c for _, _, c in roots)
    check(integer(cap) and n <= 2 * cap and cap < n, "need ceil(n/2) <= cap < n")
    slopes = [
        -a / (a * a + b + abs(a)) if a * a + b > 144 else F()
        for a, b, _ in roots
    ]
    return n, roots, slopes


BITS = 54


def solve(data, cap, limit=4096, window=False):
    n, roots, slopes = instance(data, cap)
    counts = [c for _, _, c in roots]
    labels = [j for j, c in enumerate(counts) for _ in range(c)]
    indices = None
    if window:
        from window import choose

        masses = [
            1 / (a * a + b) if a * a + b > 144 else None for a, b, _ in roots
        ]
        indices = choose(n, n - cap, masses, counts, slopes)
    used = indices is not None
    if not used:
        indices = subset([slopes[t] for t in labels], n - cap)
    a = [0] * len(counts)
    for i in indices:
        a[labels[i]] += 1
    b = [c - v for c, v in zip(counts, a)]
    sites = [(x, y) for x, y, _ in roots]
    certs = [norm_certificate(sites, row, BITS, limit) for row in (counts, a, b)]
    t, l, r = [p["bounds"] for p in certs]
    return {
        **({"window": True} if used else {}),
        "cap": cap,
        "allocation": [a, b],
        "norms": certs,
        "log_bits": BITS,
        "log_cost": [max(0, l[0] + r[0] - t[1]), l[1] + r[1] - t[0]],
    }


def verify(data, cap, certificate):
    n, roots, slopes = instance(data, cap)
    keys = {"allocation", "cap", "norms", "log_bits", "log_cost"}
    check(type(certificate) is dict, "certificate")
    if "window" in certificate:
        check(certificate["window"] is True, "window")
        keys.add("window")
    check(set(certificate) == keys, "certificate")
    check(integer(certificate["cap"]) and certificate["cap"] == cap, "wrong cap")
    check(integer(certificate["log_bits"]) and certificate["log_bits"] == BITS, "bits")
    counts = [m for _, _, m in roots]
    rows = certificate["allocation"]
    check(type(rows) is list and len(rows) == 2, "matrix")
    for row in rows:
        check(type(row) is list and len(row) == len(roots), "row")
        check(all(integer(x) and x >= 0 for x in row) and sum(row) <= cap, "degree")
    check([x + y for x, y in zip(*rows)] == counts, "identity")
    mean = sum(c * w for c, w in zip(counts, slopes)) / n
    variance = sum(c * (w - mean) ** 2 for c, w in zip(counts, slopes))
    dev = sum(d * (w - mean) for d, w in zip(rows[0], slopes))
    if certificate.get("window"):
        check(all(a * a + b > 144 for a, b, _ in roots), "distant roots")
        weights = [1 / (a * a + b) for a, b, _ in roots]
        u = sum(t * c for t, c in zip(weights, counts))
        check(0 < u < F(1, 144), "small mass")
        alpha = F(n - cap, n)
        r = F(1)
        while r**3 >= 8 * alpha * u:
            r /= 2
        check(64 * alpha < r and r**3 >= alpha * u, "window regime")
        energy = sum(t * c for t, c in zip(weights, rows[0]))
        check(abs(dev) <= 18 * r * r, "centered sum")
        check(energy <= 8 * r * r, "selected mass")
        check(sum(rows[0]) * u <= 2 * n * r * r, "selected size")
    else:
        check(n * (n - 1) * dev**2 <= (n - cap) ** 2 * variance, "scalar bound")
    proofs = certificate["norms"]
    check(type(proofs) is list and len(proofs) == 3, "cover list")
    t, l, r = [one_norm(rec, roots, row, BITS) for rec, row in zip(proofs, [counts, *rows])]
    lo, hi = interval(certificate["log_cost"])
    check(lo == max(0, l[0] + r[0] - t[1]) and hi == l[1] + r[1] - t[0], "cost")
    check(0 <= hi - lo <= 12, "log precision")
    return lo, hi


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("input", type=Path)
    arg.add_argument("cap", type=int)
    arg.add_argument("--limit", type=int, default=4096)
    arg.add_argument("--check", type=Path)
    arg.add_argument("--window", action="store_true", help="use the joint cap rule")
    args = arg.parse_args()
    try:
        data = load(args.input)
        if args.check:
            lo, hi = verify(data, args.cap, load(args.check))
            print(f"Verified two factors. {lo} <= 2^{BITS} log K <= {hi}.")
        else:
            check(args.limit > 0, "need positive interval limit")
            print(json.dumps(solve(data, args.cap, args.limit, args.window), separators=(",", ":")))
    except (ValueError, ArithmeticError, OSError, TypeError) as exc:
        arg.error(str(exc))


if __name__ == "__main__":
    main()
