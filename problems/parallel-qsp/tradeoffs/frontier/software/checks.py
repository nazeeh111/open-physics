"""Exact arithmetic tests for the many-color upper bound.

Run with python3 -BSO checks.py. No floating point, assertions or
third-party packages are used. The estimates using compactness,
harmonic analysis and feedback are separate mathematical arguments.
"""

from collections import Counter
from fractions import Fraction as Q
from math import floor
from random import Random

tally = Counter()


def check(condition, name):
    if not condition:
        raise ArithmeticError(name)
    tally[name] += 1


def coord(counts):
    mean = Q(sum(counts), len(counts))
    return [mean - t for t in counts]


def vertex(k, c):
    return [Q(c, k) - (j < c) for j in range(k)]


def cap(counts, n):
    return (
        sorted(counts, reverse=True) == counts and 2 * (counts[0] - counts[-1]) <= n + 1
    )


def add(a, b):
    return [x + y for x, y in zip(a, b)]


def pair(a, b):
    return sum(x * y for x, y in zip(a, b))


def support(k, x):
    return max(pair(x, vertex(k, j)) for j in range(k)) / 2


def random_counts(k, n, rng):
    out = [0] * k
    for _ in range((n + 1) // 2):
        d = rng.randrange(k + 1)
        for j in range(d):
            out[j] += 1
    return out


def run_counts(rng):
    for k in range(2, 18):
        for n in range(1, 50):
            for _ in range(7):
                sums = [0] * k
                slots = n + 1
                while slots >= 2 and rng.randrange(6):
                    m = rng.randint(1, slots - 1)
                    slots -= m + 1
                    sums = add(sums, random_counts(k, m, rng))
                check(cap(sums, n), "small-list child merge")
                for _ in range(rng.randrange(2 * k + 1)):
                    pos = sums.index(min(sums))
                    sums[pos] += 1
                    check(cap(sums, n), "first minimum remains feasible")
                q = coord(sums)
                scaled = [Q(2, n + 1) * q0 for q0 in q]
                weights = [scaled[j] - scaled[j - 1] for j in range(1, k)]
                check(min(weights) >= 0 and sum(weights) <= 1, "simplex weights")
                trial = [rng.randint(-100, 100) for _ in range(k)]
                check(
                    pair(q, trial) <= (n + 1) * support(k, trial),
                    "support-function control",
                )
                if n == 1:
                    check(q == vertex(k, sum(sums) % k), "plane balancing")


def run_crossings(rng):
    for k in range(2, 11):
        for _ in range(40):
            d = rng.randint(0, 11)
            orders = [rng.randint(1, 12) for _ in range(d)]
            q = [coord(random_counts(k, n, rng)) for n in orders]
            u = [[a / (n + 1) for a in v] for v, n in zip(q, orders)]
            parent = coord(random_counts(k, rng.randint(1, 9), rng))
            laws = [
                [Q(rng.randrange(-70, 80), 17) for j in range(k)]
                for i in range(2 * d + 2)
            ]
            med = laws[-1]
            outer = laws[-2]
            marked = laws[:d]
            gaps = laws[d : 2 * d - 1] if d else []
            rel = lambda f, med=med: [a - b for a, b in zip(med, f)]
            first = -pair(parent, rel(outer))
            lastloss = pair(u[-1], rel(outer)) if d else 0
            actual = first + sum(pair(x, rel(f)) for x, f in zip(q, marked))
            wind = sum(n * support(k, rel(f)) for n, f in zip(orders, marked))
            winding_loss = wind - sum(
                n * pair(v, rel(f)) for n, v, f in zip(orders, u, marked)
            )
            real = sum(support(k, rel(f)) for f in gaps)
            aux = -sum(pair(v, f) for v, f in zip(u, marked))
            aux += sum(pair(v, f) for v, f in zip(u, gaps))
            if d:
                aux += pair(u[-1], outer)
            gaploss = real - sum(pair(v, rel(f)) for v, f in zip(u, gaps))
            check(
                actual == first + wind - winding_loss + aux + lastloss + real - gaploss,
                "crossing decomposition",
            )
            check(min(winding_loss, gaploss) >= 0, "gap and winding slack")
            check(abs(lastloss) <= sum(map(abs, rel(outer))), "last marker loss")
            prefix = [0] * k
            for v in u:
                prefix = add(prefix, v)
                check(max(map(abs, prefix)) <= Q(1, 2), "virtual primitive")
                prefix = add(prefix, [-x for x in v])
            check(prefix == [0] * k, "regional balance")


def run_profiles(rng):
    for k in range(2, 301):
        c = (2 * (k - 1) + 2) // 3
        score = c * (c - 1) + 4 * c * (k - c)
        values = [
            sum(max(2 * r, 4 * d if r >= d else 0) for r in range(k)) for d in range(k)
        ]
        check(max(values) == score, "one-end exact envelope")
        check(4 * ((k * k) // 4) <= score, "rounding fits one end")
    for k in range(2, 21):
        h = Q(k * k // 4, k)
        for _ in range(70):
            s = Q(rng.randint(1, 27), 27)
            c, d = [rng.randrange(k) for _ in range(2)]
            v, w = vertex(k, c), vertex(k, d)
            check(sum(max(x, y) for x, y in zip(v, w)) <= h, "two signed prefixes")
            cutoff = [Q(i, 2 * k) for i in range(k)]
            ve, we = [vertex(k, rng.randrange(k)) for _ in range(2)]
            A = [s * x + (1 - s) * max(b, y) for x, b, y in zip(v, cutoff, ve)]
            B = [s * x + (1 - s) * max(b, y) for x, b, y in zip(w, cutoff, we)]
            shift = (sum(A) - sum(B)) / k
            targets = [(x - y - shift) / s for x, y in zip(A, B)]
            z = list(map(floor, targets))
            for i in sorted(range(k), key=lambda i: z[i] - targets[i])[: -sum(z)]:
                z[i] += 1
            check(sum(z) == 0, "integer tilt total")
            check(
                sum(max(0, a - b) for a, b in zip(targets, z)) <= h, "integer tilt loss"
            )
            check(
                sum(max(a - s * t, b) for a, b, t in zip(A, B, z))
                <= max(sum(A), sum(B)) + s * h,
                "post-tilt ceiling",
            )


def run_positions():
    # Actual rational root inventories on [0,1].  Repetition is compressed.
    # Angular centers are never used in the one-third proof.
    for bits in (12, 35, 70, 204, 512, 1200):
        n = 1 << bits
        tiny = Q(1, n)
        near = 1 << (bits // 3)
        roots = [
            (Q(1, 2) + tiny, Q(1, 4), n - 1),
            (Q(1, 2) - tiny, Q(3), n + 1),
            (Q(1, 2), Q(0), n // 4),
            (Q(5), Q(n), n // 8),
            (tiny, tiny * tiny, near),
            (1 - tiny, tiny * tiny, near),
        ]
        for end in (0, 1):
            work = [(1 - a if end else a, b, m) for a, b, m in roots]
            background = [t for t in work if t[0] * t[0] + t[1] * t[1] > Q(1, 10000)]
            slope = sum(m * a / (a * a + b * b) for a, b, m in background)
            square = sum(m / (a * a + b * b) for a, b, m in background)
            check(square / 4 <= slope <= square, "compressed background inward slope")
            for a, b, m in work:
                u = a * a + b * b
                v = (1 - a) ** 2 + b * b
                if u > Q(1, 10000) and v > Q(1, 10000):
                    check(
                        abs(a / u - Q(1, 2) / u) == abs(u - v) / (2 * u),
                        "bisector identity",
                    )
                for x in (Q(1, 100), Q(1, 3), Q(1, 2), Q(3, 4), Q(99, 100)):
                    y = x * (1 - x)
                    d1 = (x - a) ** 2 + (y - b) ** 2
                    d2 = (x - a) ** 2 + (y + b) ** 2
                    check(
                        4 * d1 * d2 <= (2 * max(u, v) - x * (1 - x)) ** 2,
                        "complex chord deficit",
                    )
        print(
            "inventory degree bits",
            sum(m for a, b, m in roots).bit_length(),
            "six physical sites, near multiplicity bits",
            near.bit_length(),
        )


rng = Random(364015)
run_counts(rng)
run_crossings(rng)
run_profiles(rng)
run_positions()
for name in sorted(tally):
    print(name, tally[name])
