"""Exact finite checks of terminal rounding, projected slopes and stability."""

from collections import Counter
from fractions import Fraction as R
from itertools import product
from random import Random

counts = Counter()
rng = Random(161297)


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)
    counts[label] += 1


def endpoint_examples():
    for h in range(10, 157, 6):
        d = R(1, h)
        # Coefficients include both extremes of the allowed range.
        for c in [R(1, 32), R(1, 27), R(1, 24)]:

            def W(x, c=c, h=h, d=d):
                return (
                    1
                    - c * h**4 * x * x * (x - d) ** 2 * (1 - d - x) ** 2 * (1 - x) ** h
                )

            require(W(-2 * d) < 0 < W(-d), "real negative root brackets")
            require(all(W(x) == 1 for x in (0, d, 1 - d, 1)), "exact contacts")
            for x in [R(i, 24) for i in range(25)]:
                require(R(1, 2) <= W(x) <= 1, "unit interval tests")
            # Triangle bounds on |1-W(z)| when z is within d/10 of either end.
            r = d / 10
            nearzero = c * h**4 * r**2 * (d + r) ** 2 * (1 - d + r) ** 2 * (1 + r) ** h
            nearone = c * h**4 * (1 + r) ** 2 * (1 - d + r) ** 2 * (d + r) ** 2 * r**h
            require(max(nearzero, nearone) < R(1, 2), "two zero-free disks")
            # Construct coefficients by exact multiplication of the linear factors.
            coeff = [c * h**4]
            for a, b in [(0, 1), (0, 1), (-d, 1), (-d, 1), (1 - d, -1), (1 - d, -1)] + [
                (1, -1)
            ] * h:
                coeff = [a * t + b * s for t, s in zip(coeff + [0], [0] + coeff)]
            coeff = [1 - coeff[0]] + [-x for x in coeff[1:]]
            require(len(coeff) == h + 7 and coeff[-1] != 0, "degree")
            require(
                coeff[1] == 0 and sum(i * v for i, v in enumerate(coeff)) == 0,
                "outer reciprocal sums vanish by logarithmic derivative",
            )
        for k in [3, 33, 3 * (2 ** (2 * h) + 1)]:
            m = k * 2**h + k // 3
            markers = 2 * k // 3
            n = 2 * markers + 2 * (h + 6) * m
            require(n % k == 0 and 3 * markers == 2 * k, "degree and residue")
            require(R(markers, k) == R(2, 3), "remaining slope")


def peak(n, i):
    # Exact norm of x^i (1-x)^(n-i) on [0,1].
    return R(i**i * (n - i) ** (n - i), n**n)


def optimal(k, n):
    dp = [R(1)]
    for j in range(k):
        size = n // k + int(j < n % k)
        vals = [peak(size, i) for i in range(size + 1)]
        dp = [
            min(
                dp[a - i] * vals[i]
                for i in range(max(0, a - len(dp) + 1), min(a, size) + 1)
            )
            for a in range(size + len(dp))
        ]
    return [v / peak(n, i) for i, v in enumerate(dp)]


def stability():
    for n in range(2, 17):
        bounds = [R(1)] + [
            R((n + d) ** (n + d), (n - d) ** (n - d) * d ** (2 * d))
            for d in range(1, n + 1)
        ]
        for d in range(1, n + 1):
            for i in range(n - d + 1):
                for j in range(d + 1):
                    ratio = peak(n - d, i) / peak(n, i + j)
                    require(1 <= ratio <= bounds[d], "block removal norm")
        for k in range(2, n + 1):
            costs = optimal(k, n)
            for x in range(n + 1):
                for y in range(x + 1, n + 1):
                    d = y - x
                    require(
                        max(costs[x] / costs[y], costs[y] / costs[x]) <= bounds[d] ** 2,
                        "optimal cost after replacements",
                    )


def rounded_pairs():
    # Start with a convex mixture of feasible row assignments. Check existence
    # of an integral replacement preserving both class-group floors and ceilings,
    # by a separate dynamic program over the three row classes.
    for l in range(4, 11):
        groups = [[0, 1], [2, 3]] + [[i] for i in range(4, l)]
        for _ in range(24):
            numbers = [rng.randrange(4) for _ in range(l)]
            slots = [j for j, m in enumerate(numbers) for _ in range(m)]
            n = len(slots)
            denom = rng.randrange(2, 20)
            rowclass = [rng.randrange(3) for _ in range(n)]
            totals = [[0] * len(groups) for _ in range(3)]
            togroup = {j: i for i, cols in enumerate(groups) for j in cols}
            for _ in range(denom):
                rng.shuffle(slots)
                for h, j in zip(rowclass, slots):
                    totals[h][togroup[j]] += 1
            poss = {(0, 0, 0)}
            for i, group in enumerate(groups):
                target = sum(numbers[j] for j in group)
                choices = [
                    range(totals[h][i] // denom, -(-totals[h][i] // denom) + 1)
                    for h in range(3)
                ]
                states = [v for v in product(*choices) if sum(v) == target]
                poss = {
                    tuple(x + y for x, y in zip(p, v)) for p in poss for v in states
                }
            require(
                tuple(rowclass.count(h) for h in range(3)) in poss,
                "independent class-pair rounding feasibility",
            )


def strict_margins():
    for den in range(6, 96):
        for num in range(1, den):
            a = R(num, den)
            m = max(1, (2 * den + 3 * num) // (6 * num))
            low = R(0)
            high = R(2)
            for s in [R(0), a, R(1), min(1, m * a)]:
                f = s - m * min(s, a)
                low = max(low, max(0, f) - R(2, 3) * s)
                high = min(high, (1 - s) * R(1, 3) + f)
                for v in [R(0), R(7, 8), 1, R(9, 8), 2, 3]:
                    # If the floor bars absence, only an actual terminal root is used.
                    bound = -f + s * max(0, 2 - v)
                    require(
                        -f <= bound and (v >= 1 or m * min(s, a) <= bound),
                        "pointwise donor alternatives",
                    )
            require(high - 2 * low >= min(a, 1 - a) / 6, "two-donor strict margin")


if __name__ == "__main__":
    endpoint_examples()
    stability()
    rounded_pairs()
    strict_margins()
    for key in sorted(counts):
        print(counts[key], key)
