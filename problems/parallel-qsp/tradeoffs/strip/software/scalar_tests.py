"""Independent checks for the partition theorem. Uses only Python's standard library."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import log, sqrt, tanh

checks = Counter()


def loss(sums):
    return sum(max(0, s) for s in sums) - max(0, sum(sums))


def bounds(k, q):
    n = k * q
    h = F(k * k // 4, k)
    if q % 2:
        c = 2 * h * F(n, n + n % 2)
    else:
        c = max(F(2 * q * r * (k - r), n + 2 * r) for r in range(1, k // 2 + 1))
    return c


def exhaustive_minimum(q):
    # Anchor the first item in a group. Try every set of q-1 partners.
    @lru_cache(None)
    def positive_sum(xs):
        if not xs:
            return 0
        if q == 1:
            return sum(max(0, x) for x in xs)
        if len(xs) == q:
            return max(0, sum(xs))
        return min(
            max(0, xs[0] + sum(xs[i] for i in g))
            + positive_sum(tuple(xs[i] for i in range(1, len(xs)) if i not in g))
            for g in combinations(range(1, len(xs)), q - 1)
        )

    return lambda xs: positive_sum(xs) - max(0, sum(xs))


def assign(xs, scale, k, q):
    # Original weights are xs / scale. Carry the transformed ones as integers.
    n = k * q
    original = sorted((x if sum(xs) >= 0 else -x for x in xs), reverse=True)
    total = sum(original)
    ys = [n * x - total for x in original]
    den = n * scale + total
    if not (sum(ys) == 0 and max(map(abs, ys)) <= den):
        raise ArithmeticError("failed scalar or geometric test number 50")
    if not (all((scale * y <= den * x for x, y in zip(original, ys)))):
        raise ArithmeticError("failed scalar or geometric test number 51")
    half = q // 2
    middle = k * half
    wide = (ys[middle] - ys[middle + k - 1]) * (n + 1) > 2 * n * den
    old, new = [0] * k, [0] * k
    for b in range(q):
        if q % 2 == 0:
            order = range(k) if b < half else reversed(range(k))
        elif k % 2 == 0:
            order = range(k)
        elif wide:
            order = range(k) if b == half else reversed(range(k))
        else:
            order = sorted(range(k), key=new.__getitem__)
        for pos, j in enumerate(order, start=b * k):
            old[j] += original[pos]
            new[j] += ys[pos]
    if not (den * loss(old) <= scale * loss(new)):
        raise ArithmeticError("failed scalar or geometric test number 68")
    if k % 2 and q % 2 and wide:
        checks["wide middle"] += 1
    return old, new, den


def scalar():
    for k in range(2, 14):
        for q in range(1, 10):
            n = k * q
            c = bounds(k, q)
            exact = exhaustive_minimum(q) if n <= 10 or (k, q) == (5, 3) else None
            if exact:
                for xs in combinations_with_replacement(range(-2, 3), n):
                    old, new, den = assign(xs, 2, k, q)
                    if not (exact(xs) <= loss(old) and loss(new) <= den * c):
                        raise ArithmeticError("failed scalar or geometric test number 83")
                    checks["grid"] += 1
                    checks["nonzero total"] += int(sum(xs) != 0)
            best = 0
            for i in range(1, n):
                den = max(i, n - i)
                xs = (n - i,) * i + (-i,) * (n - i)
                r = i % k
                expected = F(q * r * (k - r), den)
                best = max(best, expected)
                old, _, _ = assign(xs, den, k, q)
                if not (F(loss(old), den) == expected):
                    raise ArithmeticError("failed scalar or geometric test number 94")
                if exact:
                    if not (F(exact(xs), den) == expected):
                        raise ArithmeticError("failed scalar or geometric test number 96")
                    checks["exhaustive two-site"] += 1
                checks["two-site"] += 1
            if not (best == c):
                raise ArithmeticError("failed scalar or geometric test number 99")
            for i in range((n + 1) // 2):
                for j in range(n // 2 + 1, n + 1):
                    den = j - i
                    xs = (den,) * i + (n - i - j,) * (j - i) + (-den,) * (n - j)
                    if not (sum(xs) == 0):
                        raise ArithmeticError("failed scalar or geometric test number 104")
                    old, _, _ = assign(xs, den, k, q)
                    if not (loss(old) <= c * den):
                        raise ArithmeticError("failed scalar or geometric test number 106")
                    checks["two-gap vertices"] += 1
                    if q % 2:
                        continue
                    a, b = n // 2 - i, j - n // 2
                    r, v = a % k, b % k
                    # Compare the whole vector with direct group totals, including signs.
                    if not (
                        [k * x for x in reversed(old)]
                        == [
                            2 * (a * (k * (ell < v) - v) - b * (k * (ell < r) - r))
                            for ell in range(k)
                        ]
                    ):
                        raise ArithmeticError("failed scalar or geometric test number 113")
                    if r > v:
                        a, b, r, v = b, a, v, r
                    pieces = [
                        r * (b * (k - r) - a * (k - v)),
                        (k - v) * (a * v - b * r),
                        (v - r) * (a * (k - v) + b * r),
                    ]
                    if not (k * loss(old) == 2 * max(pieces)):
                        raise ArithmeticError("failed scalar or geometric test number 119")
                    checks["even signed vectors"] += 1


def strip():
    for c in (0.125, 0.5, 0.7, 1 / sqrt(2)):
        logratio = log((1 + c) / (1 - c))
        kappa = (1 - c) ** 2 * (1 - 2 * c * c) / (4 * (1 - c * c))
        for j in range(-16, 17):
            real = -tanh(j * logratio / 32)
            if not (abs(log((1 - real) / (1 + real)) / logratio - j / 16) < 2e-14):
                raise ArithmeticError("failed scalar or geometric test number 129")
        for x in [j / 32 for j in range(-32, 33)] + [c * c, -c * c]:
            lam = (
                1
                if abs(x) >= c * c
                else 0.5 + log((c + abs(x)) / (c - abs(x))) / (2 * logratio)
            )
            if x < 0:
                lam = 1 - lam
            for j in range(-20, 21):
                for y in (0, 0.01, 0.5, 2, 100):
                    z = complex(c * j / 20, y)
                    if x == z:
                        continue
                    gap = (
                        lam * log(abs(1 - z)) + (1 - lam) * log(abs(-1 - z)) - log(abs(x - z))
                    )
                    if not (gap + 2e-14 >= kappa * (1 - abs(x)) / (1 + abs(z) ** 2)):
                        raise ArithmeticError("failed scalar or geometric test number 140")
                    checks["strip grid"] += 1
    a = 0.708
    if not (a * a > 1 - a * a):
        raise ArithmeticError("failed scalar or geometric test number 143")


if __name__ == "__main__":
    scalar()
    strip()
    print(dict(checks))
