"""Independent exact interval validation of the all-q endpoint family.

No floating-point norms. The approximating polynomial uses dyadic roots
and slope. Integer Bernstein coefficients, recursively subdivided, control
the whole interval. A Lipschitz bound transfers to the actual algebraic
roots. Partitions are enumerated as restricted growth strings.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import prod, factorial
from functools import lru_cache

U = 1 << 107
EPS = 1 << 53


def require(ok):
    if not ok:
        raise ArithmeticError("failed interval test")


def cheb_scaled(m, p, v):
    # v^m T_m(p/v)
    s, t = 1, p
    for _ in range(1, m):
        s, t = t, 2 * p * t - v * v * s
    return t


def isolate(d, q, m):
    N = d * q - m
    # a = c / S = 32m/(27N)
    A, V = 32 * m, 27 * N
    T = cheb_scaled(m, 2 * V - A, A)
    # B^N = T / A^m.
    left, right = U, 2 * U
    target = T * U ** N
    require(left ** N * A ** m < target < right ** N * A ** m)
    while left + 1 < right:
        test = (left + right) // 2
        if test ** N * A ** m <= target:
            left = test
        else:
            right = test
    b = left

    def value(x):
        return cheb_scaled(m, A * U - 2 * V * x, A * U)

    # Isolate m disjoint sign reversals, then count by degree.
    roots = []
    left = 0
    for j in range(1, 32 * m * m + 1):
        right = U * A * j // (V * 32 * m * m)
        if value(left) * value(right) < 0:
            previous = right
            sign = value(left) > 0
            while left + 1 < right:
                test = (left + right) // 2
                if value(test) == 0:
                    left = test
                    break
                if (value(test) > 0) == sign:
                    left = test
                else:
                    right = test
            roots.append(left)
            right = previous
        elif value(right) == 0:
            roots.append(right)
        left = right
    require(len(roots) == m and 0 < roots[0] and 2 * (roots[-1] + 1) < U)
    require(all(x + 1 < y for x, y in zip(roots, roots[1:])))
    for x in roots:
        require(value(x) == 0 or value(x) * value(x + 1) < 0)
    return b, roots


def bernstein(factors):
    # Factors specified by integer numerator endpoint values and denominator.
    a = [1]
    den = 1
    for x, y, v in factors:
        a = [x * i + y * j for i, j in zip(a + [0], [0] + a)]
        den *= v
    n = len(a) - 1
    den *= factorial(n)
    a = [u * factorial(j) * factorial(n - j) for j, u in enumerate(a)]
    best = max(abs(a[0]), abs(a[-1])) * EPS // den
    active = [(a, den)]
    while active:
        a, den = active.pop()
        upper = max(map(abs, a))
        if upper * EPS <= den * (best + 2):
            continue
        left = [a[0] << n]
        right = [a[-1] << n]
        for k in range(n-1, -1, -1):
            a = [v + w for v, w in zip(a, a[1:])]
            left.append(a[0] << k)
            right.append(a[-1] << k)
        den <<= n
        best = max(best, abs(a[0]) * EPS // den)
        active.extend([(left, den), (right[::-1], den)])
    # Changing any marker by 1/U changes its factor by at most 4/U.
    # Changing b by 1/U changes a common factor by at most 1/U.
    # All factors have absolute value <= 2.
    err = Q(4 * n * 2 ** n, U)
    return Q(best, EPS) - err, Q(best + 2, EPS) + err


def distributions(m, q):
    def visit(labels):
        if len(labels) == m:
            yield labels
        else:
            for j in range(max(labels) + 2):
                if labels.count(j) < q:
                    yield from visit(labels + (j,))
    yield from visit((0,))


def run(d, q, m):
    n = d * q
    b, roots = isolate(d, q, m)
    full = (1 << m) - 1

    @lru_cache(None)
    def interval(mask, size):
        chosen = [x for j,x in enumerate(roots) if mask & (1 << j)]
        t = size - len(chosen)
        require(0 <= t <= n - m)
        return bernstein([(-x, U - x, U - x) for x in chosen] + [(-b, U, U)] * t)

    low, high = interval(full, n)
    require(low <= 1 <= high and high - low < Q(1, 1 << 46))
    trials = list(distributions(m, q))
    total = 0
    for p in range(1, d//2 + 1):
        r = min(m,p)
        l = Q(b + 1, U) ** (-p*q + r) * prod(Q(U-x-1,x+1) for x in roots[:r])
        h = Q(b, U) ** (-p*q + r) * prod(Q(U-x,x) for x in roots[:r])
        obs = []
        for labels in trials:
            packs = tuple(sum(1 << j for j, t in enumerate(labels) if t == i)
                          for i in range(d))
            covered = set(sum(sel) for sel in combinations(packs,p))
            total += len(covered)
            products = []
            for mask in covered:
                f, F = interval(mask, p*q)
                g, G = interval(full ^ mask, n-p*q)
                products.append((f*g/high, F*G/low))
            lo, hi = map(max, zip(*products))
            require(hi >= l)
            if p >= m or len(set(labels)) == m:
                require(lo <= h)
            obs.append((lo,hi))
        lo, hi = map(min, zip(*obs))
        require(max(lo,l) <= min(hi,h))
        require(max(hi,h)-min(lo,l) <= Q(1,1<<40)*l)
    print(d,q,m,len(trials),total,interval.cache_info().misses)
    return len(trials),total,interval.cache_info().misses


if __name__ == "__main__":
    print("d q m assignments distinct_masks_over_all_draws norm_intervals")
    summary = []
    for m in range(1, 6):
        for q in (2, 3, 4):
            for d in (2*m, 2*m+1, 2*m+3):
                summary.append(run(d,q,m))
    print("Totals",len(summary),list(map(sum,zip(*summary))))
