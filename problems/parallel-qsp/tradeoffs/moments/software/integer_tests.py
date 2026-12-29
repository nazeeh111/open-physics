"""Independent tests for the three-test integer model in Frontier.lean.

Run with python3 -BSO software/integer_tests.py. Uses only the standard library.
The last examples enclose model scores, not continuous polynomial norms.
"""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from math import comb, isqrt
from random import Random


def check(test, message):
    if not test:
        raise ValueError(message)


def allocation(k, a, L, p, ell, d):
    """All labeled tables of site counts, with equivalent partial sums merged.

    Store the best score and the number of tables for each state, including
    suboptimal tables in the count. The slot calculation uses raw nonnegative
    multiplicities, independent of the signed transfer formula.
    """
    options = []
    for e in range(a + 1):
        for x in range(2 * L + 2 - e):
            y = 2 * L + 1 - e - x
            value = max(p - ell * e + d * (y - L), 0, -d * (y - L))
            loss = max(L - x, 0) + max(L - y, 0)
            options.append((e, y, loss, max(e - 1, 0), value))
    table = {(0, 0, 0, 0): (0, 1)}
    for done in range(1, k + 1):
        nxt = {}
        left = (k - done) * (2 * L + 1)
        for (E, Y, B, C), (best, count) in table.items():
            for e, y, loss, collision, value in options:
                need_e = a - E - e
                need_y = k * L - Y - y
                if min(need_e, need_y) < 0 or need_e + need_y > left:
                    continue
                key = E + e, Y + y, B + loss, C + collision
                new = best + value
                prev, old_count = nxt.get(key, (new, 0))
                nxt[key] = min(prev, new), old_count + count
        table = nxt
    check(all(E == a and Y == k * L for E, Y, _, _ in table), "totals")
    return {(B, C): item for (_, _, B, C), item in table.items()}


def price(n, B, p, d):
    s, M = p // (2 * d), B // 2
    b = p - d * s
    g = max(b - d * (s + 1), 0)
    return max(n * p - d * M, n * (b + g * s) - g * M, n * (b - g))


def rows(k, a, B, s, helpful):
    """Compressed assignment as (multiplicity, exception, signed transfer)."""
    n = k - a
    units = min(B // 2, n * (s + int(helpful)))
    for group, e, sign in ((n, 0, 1), (a, 1, -1)):
        q, r = divmod(units, group)
        yield group - r, e, sign * q
        if r:
            yield r, e, sign * (q + 1)


def verify_rows(k, a, L, B, plan):
    E = X = Y = loss = 0
    for count, e, z in plan:
        x, y = L + 1 - e + z, L - z
        check(count > 0 and min(e, x, y) >= 0, "negative count")
        E += count * e
        X += count * x
        Y += count * y
        loss += count * (max(L - x, 0) + max(L - y, 0))
    check((E, X, Y) == (a, k * L + k - a, k * L), "reconstruction")
    check(loss <= B, "deficit limit")


def composition_count(amount, parts):
    if amount < 0:
        return 0
    if not parts:
        return int(amount == 0)
    return comb(amount + parts - 1, parts - 1)


def independent_count(k, a, L):
    # For each vector of exception counts e, count choices of y summing
    # to kL by inclusion-exclusion on y_i > 2L+1-e_i. Group a subset by
    # its size j and the total exception count b on that subset.
    check(a <= 2 * L + 1, "exception cap")
    return sum(
        (-1) ** j
        * comb(k, j)
        * composition_count(b, j)
        * composition_count(a - b, k - j)
        * composition_count(k * L - j * (2 * L + 2) + b, k)
        for j in range(k + 1)
        for b in range(a + 1)
    )


def dual_tests():
    # Exact rational laws, signed changes and column prices for generic
    # matrices, alternating between exact and nonconstant column differences.
    rng = Random(9781)
    count = exact = collisions = 0

    def dot(x, y):
        return sum(a * b for a, b in zip(x, y, strict=True))

    def law(n):
        x = [rng.randint(1, 5) for _ in range(n)]
        return [Q(v, sum(x)) for v in x]

    for m in range(1, 7):
        r = m + 1
        for k in (2, 3, 4, 7):
            a, L = k // 2, 2
            n = k - a
            ell, p = k * 3, a * 3
            for attempt in range(20):
                data = [[rng.randint(-9, 9) for _ in range(r)] for _ in range(m)]
                if attempt % 2:
                    mu, nu = law(r), law(r)
                else:
                    mu = [Q(j == 0) for j in range(r)]
                    nu = [Q(j == 1) for j in range(r)]
                    c0 = rng.randint(-4, 4)
                    for row in data:
                        row[0] = row[1] + c0
                left = [dot(mu, row) for row in data]
                right = [dot(nu, row) for row in data]
                diff = [x - y for x, y in zip(left, right, strict=True)]
                c = (max(diff) + min(diff)) / 2
                beta = (max(diff) - min(diff)) / 2

                def tests(v, bias, cols=data, width=r):
                    return [
                        dot(v, [row[j] for row in cols]) + (bias if j == 0 else 0)
                        for j in range(width)
                    ]

                coeff = [Q(rng.randint(-5, 5), 4) for _ in range(m - 1)]
                coeff.append(-sum(coeff))
                y = tests(coeff, 1)
                check(
                    mu[0] - nu[0] - beta * sum(map(abs, coeff)) <= max(y) - min(y),
                    "weak duality",
                )

                roots = [m] * a + [0] * n + list(range(m)) * (k * L)
                rng.shuffle(roots)
                total = cost = collision = 0
                for i in range(k):
                    row = Counter(roots[i::k])
                    e = row[m]
                    v = [row[j] - L for j in range(m)]
                    total += max(tests(v, p - ell * e))
                    cost += sum(max(-x, 0) for x in v)
                    collision += max(e - 1, 0)
                dh = p * (mu[0] - nu[0]) + c
                lower = n * min(left[0] - c, right[0]) + (n + collision) * dh - beta * cost
                check(lower <= total, "aggregate dual bound")
                count += 1
                exact += int(beta == 0)
                collisions += int(collision > 0)
    print("Dual tests", count, "constant differences", exact, "with collisions", collisions)


def small():
    stats = Counter()
    for k in range(2, 8):
        a = k // 2
        n = k - a
        for num, den in (
            (1, 1),
            (3, 2),
            (2, 1),
            (5, 2),
            (3, 1),
            (7, 2),
            (4, 1),
            (5, 1),
            (15, 2),
        ):
            p, d, ell = a * num, a * den, k * num
            s = p // (2 * d)
            G = (n * (s + 1) + a - 1) // a
            if p + d * G > ell:
                continue
            L = max(s + 1, G) + k % 2
            table = allocation(k, a, L, p, ell, d)
            check(
                sum(count for _, count in table.values()) == independent_count(k, a, L),
                "independent labeling count",
            )
            stats["inputs"] += 1
            for (cost, collisions), (best, count) in table.items():
                model = price(n, cost, p, d)
                check(2 * best >= 2 * model + p * collisions, "collision penalty")
                stats["labeled tables"] += count
                stats["terminal states"] += 1
            for B in range(2 * k * L + 1):
                optimum = min(best for (b, _), (best, _) in table.items() if b <= B)
                check(optimum == price(n, B, p, d), "integer price")
                plan = list(rows(k, a, B, s, p > d * (2 * s + 1)))
                verify_rows(k, a, L, B, plan)
                direct = sum(c * max(p - ell * e - d * z, d * z, 0) for c, e, z in plan)
                check(direct == optimum, "proposed allocation")
                cont2 = max(n * p, 2 * n * p - d * B)
                check(cont2 <= 2 * optimum <= cont2 + n * d, "rounding gap")
                stats["budgets"] += 1
                stats["sharp gaps"] += int(2 * optimum == cont2 + n * d)
    check(stats["sharp gaps"] > 0, "no equality case")
    print("Small inputs", dict(stats))

    # Removing the reserve hypothesis can invalidate the formula.
    table = allocation(2, 1, 1, 6, 12, 1)
    opt = min(best for (b, _), (best, _) in table.items() if b <= 6)
    check(opt == 5 and price(1, 6, 6, 1) == 3, "capacity control")
    print("Insufficient reserve gives 5 instead of 3")


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def scale(self, c):
        return Interval(min(c * self.lo, c * self.hi), max(c * self.lo, c * self.hi))


def maximum(*terms):
    return Interval(max(x.lo for x in terms), max(x.hi for x in terms))


def unit_log(t):
    check(1 <= t <= 2, "log scale")
    w = (t - 1) / (t + 1)
    lower = 2 * sum(w**i / i for i in range(1, 46, 2))
    return Interval(lower, lower + 2 * w**47 / (47 * (1 - w * w)))


def positive_log(x):
    n, t = 0, Q(x)
    while t > 2:
        t /= 2
        n += 1
    return unit_log(t) + unit_log(Q(2)).scale(n)


def large(k, L):
    a, n = k // 2, k - k // 2
    ell = positive_log(L)
    p = ell.scale(Q(a, k))
    h = 10**30
    t = isqrt(2 * h * h)
    d = Interval(positive_log(3 + 2 * Q(t, h)).lo, positive_log(3 + 2 * Q(t + 1, h)).hi)
    s = p.lo // (2 * d.hi)
    check(s == p.hi // (2 * d.lo), "ambiguous integer")
    G = (n * (s + 1) + a - 1) // a
    check(max(s + 1, G) <= L and p.hi + d.hi * G <= ell.lo, "reserve")
    b = p - d.scale(s)
    gap = b - d.scale(s + 1)
    check(gap.lo > 0 or gap.hi < 0, "ambiguous tie")
    zero = Interval(Q(0), Q(0))
    g = maximum(gap, zero)
    print(f"{k} slots, L = {L}, s = {s}, reserve {G}")
    for B in sorted({0, 2 * n * s - 1, 2 * n * s, 2 * n * s + 2, 2 * n * (s + 1)}):
        plan = list(rows(k, a, B, s, gap.lo > 0))
        verify_rows(k, a, L, B, plan)
        M = B // 2
        expected = maximum(
            p.scale(n) - d.scale(M), (b + g.scale(s)).scale(n) - g.scale(M), (b - g).scale(n)
        )
        got = zero
        for count, e, z in plan:
            got += maximum(p - ell.scale(e) - d.scale(z), d.scale(z), zero).scale(count)
        lo, hi = max(got.lo, expected.lo), min(got.hi, expected.hi)
        check(lo <= hi, "disjoint score and exact formula")
        check(
            max(got.hi, expected.hi) - min(got.lo, expected.lo) < Q(1, 10**12),
            "interval too wide",
        )
        u = 10**12
        print(f"  B = {B}, model score in [{lo * u // 1},{-((-hi) * u // 1)}] / {u}")


def prescribed_profiles():
    """Stress the profile rescaling for m=2 in a rational peak model.

    Work in log base 2 with L and all nonzero e powers of two. The
    rational column step d is synthetic. No polynomial norms are used.
    Each compressed row records size, e, log2(e), and the signed change.
    """
    trials = big = 0
    d = Q(5, 2)
    for ell in (4, 8, 24, 50):
        L = 2**ell
        for powers in (
            (0,),
            (0, 1, 2),
            (ell - 2, 0, 1),
            (ell - 1, 0, ell - 2, 2),
            (ell, ell - 1, 1),
            (ell,),
            (ell, ell),
        ):
            a = sum(2**b for b in powers)
            for k in (2 * a, 2 * a + 1):
                n = k - len(powers)
                C = a - len(powers)
                r = Q(a, k)
                p = r * ell
                H = n * p
                mean = sum((2**b - r) * b for b in powers) / H
                for B in (C, C + k, C + 2 * k, C + 3 * k, C + int(H / 2) + 2 * k, C + k * ell):
                    T = max(0, B - C - 2 * k) / H
                    u = max(Q(1, 2), 1 - d * T / 2, mean)
                    direction = (1 - u) / d
                    plan = [(n, 0, 0, p * direction)]
                    for b in powers:
                        e = 2**b
                        theta = (1 - Q(b, ell)) / (1 - mean) if mean < 1 else 0
                        check(theta * (1 - u) <= 1 - Q(b, ell), "endpoint allowance")
                        plan.append((1, e, b, -(e - r) * ell * theta * direction))
                    total = Q(0)
                    rounded = []
                    score = adjusted = raw = error = 0
                    for count, e, b, change in plan:
                        # Pay the h_i b_i correction, then measure the
                        # residual from using the full e_i log2(e_i) term.
                        raised = p - e * ell + (e - r) * b
                        score += count * max(raised - d * change, 0, d * change)
                        low = change // 1
                        end = total + count * change
                        high_count = end // 1 - total // 1 - count * low
                        check(0 <= high_count <= count, "compressed rounding")
                        for repeats, z in ((high_count, low + 1), (count - high_count, low)):
                            if not repeats:
                                continue
                            rounded.append((repeats, e, z))
                            adjusted += repeats * max(raised - d * z, 0, d * z)
                            raw += repeats * max(raised + r * b - d * z, 0, d * z)
                            error += repeats * r * b
                        total = end
                    check(total == 0 and score == H * u, "rescaled allocation")
                    verify_rows(k, a, L, B, rounded)
                    check(abs(adjusted - score) <= k * d, "integer allowance")
                    check(0 <= raw - adjusted <= error, "endpoint residual")
                    check(adjusted >= max(H / 2, H - d * (B - C) / 2, H * mean), "aggregate")
                    trials += 1
                    big = max(big, k)
    print("Prescribed profiles", trials, "largest slot count", big)


if __name__ == "__main__":
    small()
    dual_tests()
    prescribed_profiles()
    large(3, 10**8)
    large(1_000_001, 10**40)
