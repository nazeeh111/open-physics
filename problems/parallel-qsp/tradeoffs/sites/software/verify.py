"""Independent rational checks for the two-profile estimates, CPython 3.12 -BSO.

Recomputes every finite endpoint optimum from the formulas in the paper.
The large-k checks concern rational constants and identities. A finite sample
of widths does not replace the argument for arbitrary k in the paper.
"""

from bisect import bisect_right
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations
from math import ceil, isqrt

from regions import four, six, three


def require(test, *context):
    if not test:
        raise ArithmeticError(context)


def h(k):
    return F(k * k // 4, k)


def w(k, a):
    """Values of 2k w_a."""
    return tuple(i if i < a else max(i, 2 * a) for i in range(k))


def representatives(k, g, b):
    lab = [i + (-b if i < g else g if i >= k - b else 0) for i in range(k)]
    require(sorted(n % k for n in lab) == list(range(k)))
    require(sum(lab) == k * (k - 1) // 2 and max(lab) - min(lab) < 2 * k)
    return lab


def expectation(k, g, b, z):
    """Maximize the opposite-order envelope from the error simplex.

    With z=p/q, the sorted lists A,B are in units 1/(2kq).
    Split the error simplex at m. In high slots we must add 2p(k-m)
    to kA and in low slots -2pm. The maximum of these shifted values
    with kB can be summed from the sorted differences. All operations
    before the last division are on integers.
    """
    p, q = z.numerator, z.denominator
    lab = representatives(k, g, b)
    lists = [
        sorted(q * v - 2 * p * n for v, n in zip(w(k, a), lab, strict=True)) for a in range(k)
    ]
    best = None
    for a, u in enumerate(lists):
        for f, v in enumerate(lists):
            base = k * sum(v)
            d = [k * (uu - vv) for uu, vv in zip(u, reversed(v), strict=True)]
            suffix = [0] * (k + 1)
            for j in range(k - 1, -1, -1):
                suffix[j] = suffix[j + 1] + d[j]
            for m in range(k):
                plus, minus = 2 * p * (k - m), -2 * p * m
                j = bisect_right(d, -plus)
                t = bisect_right(d, -minus)
                hi = suffix[j] + (k - j) * plus
                lo = suffix[t] + (k - t) * minus
                value = k * base + m * hi + (k - m) * lo
                if best is None or value > best[0]:
                    best = (value, a, f, m)
    raw, a, f, m = best
    lhs = F(raw + p * (k - 1) * k**3, 2 * k**3 * q)

    # Recheck the maximizer directly, without any prefix sums or denominator clearing.
    num = z * (k - 1) / 2
    for multiplicity, err in ((m, 1 - F(m, k)), (k - m, -F(m, k))):
        pairs = zip(lists[a], reversed(lists[f]), strict=True)
        num += F(multiplicity, k) * sum(
            max(F(x, 2 * k * q) + z * err / k, F(y, 2 * k * q)) for x, y in pairs
        )
    require(lhs == num, "independent maximizer evaluation", k, z)
    return lhs, (k, a, f, m)


def finite_envelopes():
    endpoints = [(F(5, 11), F(11, 20)), (F(11, 20), F(3, 5)), (F(3, 5), F(10, 11))]
    ratio_expected = [
        F(26195, 15972),
        F(264911, 161700),
        F(880381, 538560),
        F(4421, 2700),
        F(268287, 164560),
        F(6774, 4165),
    ]
    upper_expected = [
        F(3849, 2156),
        F(5137, 2940),
        F(4558, 3465),
        F(3343, 3500),
        F(821, 1260),
        F(471, 1540),
    ]
    total = 0
    for row, zs in enumerate(endpoints):
        for side, z in enumerate(zs):
            ratios, upper = [], []
            for k in (5, *range(7, 36)):
                g = k // 3 if row < 2 else 0
                b = (min(3, (k + 4) // 8), 1, 0)[row]
                value, where = expectation(k, g, b, z)
                total += k**3
                ratios.append((value / h(k), where))
                upper.append((k * (value - F(23, 14) * h(k) + F(3, 28)), where))
                b_hat = F(23, 14) * h(k) - max(F(1, 1000), F(3, 28) - F(2, k))
                require(value <= b_hat, "proposed threshold", row, z, k, value)
                require(value / h(k) < F(23, 14) - F(1, 1000), "ratio", k, value)
            pos = 2 * row + side
            for data, expected in zip(
                (ratios, upper),
                (ratio_expected, upper_expected),
                strict=True,
            ):
                require(max(data)[0] == expected[pos], row, side, max(data), expected[pos])
            print(
                "row",
                row + 1,
                "z",
                z,
                "max ratio",
                max(ratios)[0],
                "scaled excess",
                max(upper)[0],
                "at k,a,f,m",
                max(upper)[1],
            )
    require(total == 2379504, total)
    print("integer triples at table endpoints across the three windows", total)
    control = expectation(3, 1, 0, F(5, 11))[0] / h(3)
    require(control == F(731, 396) > F(23, 14))
    print("out-of-domain k=3 first endpoint control ratio", control)


def analytical_constants():
    # Final interpolation bounds use complete squares and a convex chord.
    x = F(1, 36)
    zl, zh = F(5, 11), F(3, 5)
    a_min, a_max = F(35, 108), F(37, 108)
    beta_max = F(2, 11) + x / 2
    require((3 * zl - 1) / 12 > 5 * x / 6)
    require(zl * a_min > (1 - zl) * beta_max)
    require(a_max + beta_max * (1 + zl) / (1 - zl) < 1)
    require(1 - zl + F(1, 10) * F(3, 11) + zh * x / 2 < (2 - zh) * (1 - a_max))
    gap = (1 - zl) / 2 + (1 - zl) / (zl * (2 - zl)) * (
        (1 - zl) * F(2, 11) / 2 + (1 + 3 * zl) * x / 4
    )
    require(gap == F(727, 2244) < a_min)
    require(a_min - F(3, 11) > x / 2)
    require(zl * (F(1, 8) - x / 2) > F(1, 22))
    require((F(1, 4) + zh**2 / 16) / (2 - zh) + F(23, 56) < F(5, 8))
    require((a_max - F(1, 4)) ** 2 + F(3, 11) ** 2 < F(1, 8))

    def complete(a, b, c):
        return c + b**2 / (4 * a)

    require(F(3, 484) - F(1, 168) == F(5, 20328))
    require(complete(F(5, 20328), F(1, 140), F(107, 56)) == F(6869, 3500) < 2)
    require(complete(F(1, 224), F(3, 28), F(5, 8)) == F(71, 56) < 2)
    require(F(3, 28) + a_max / 100 < F(1, 9))
    require(F(7, 8) * (F(1, 14) - F(1, 50)) ** 2 == F(81, 35000))
    require(complete(F(81, 35000), F(1, 9), F(5, 8)) < 2)

    def Q(t):
        return F(5, 64) / t + (1 + t) / 16

    mid = F(1, 14)
    require(Q(mid) <= F(119, 100) and F(5, 8) + F(119, 100) + F(1, 56) < 2)
    chords = []
    for a, b in ((F(1, 50), F(1, 25)), (F(1, 25), mid)):
        slope = (Q(b) - Q(a)) / (b - a)
        base = Q(a) + slope * (mid - a)
        chords.append(complete(1134, 9 + slope, F(5, 8) + base))
    require(chords == [F(74905, 57344), F(106625, 57344)] and max(chords) < 2)

    # Verify both identities after clearing denominators at enough distinct points.
    # The shifted base identity has degrees at most 4 in z and 2 in delta.
    for j in range(1, 8):
        z = F(j, 9)
        t, lam, b0 = z - F(1, 2), (1 - z) / 2, (3 - 5 * z) / 4
        plain = z / 2 - t * z / 3 + t * z**2 / 9 + (1 - z + t * z / 3) ** 2 / (2 - z)
        require(plain == F(5, 12) - t * (1 - z) / 6)
        for delta in (F(-1), F(0), F(1)):
            c = z * (b0 + delta) - t * lam
            N = (1 - z) * (1 - b0 - delta) - c
            require(N == z * (2 - z) / 2 - delta)
            base = z / 2 + c + N**2 / (2 - z) + t * lam**2
            require(base == F(23, 56) - F(7, 8) * (z - F(4, 7)) ** 2 + delta**2 / (2 - z))
    print("rational constants and identities passed, plateau threshold", gap)
    print("large-width chord bounds", *(str(c) for c in chords))


def discrete_checks():
    for k in range(2, 81):
        lists = [w(k, a) for a in range(k)]
        value = max(sum(map(max, x, y)) for i, x in enumerate(lists) for y in lists[i:])
        u = (k + 2) // 4
        require(2 * value == k * (k - 1) + 2 * u * (2 * k + 1 - 4 * u))
        require(F(value, 2 * k) <= 3 * h(k) / 2)
    print("discrete gamma checked for k=2 through 80")

    # An independent finite check on the cyclic difference premise.
    for k in range(2, 10):
        seen = {
            tuple(sorted((v - i) % k for i, v in enumerate(p))) for p in permutations(range(k))
        }
        wanted = {d for d in combinations_with_replacement(range(k), k) if sum(d) % k == 0}
        require(seen == wanted, "cyclic differences", k)
    print("all zero-sum residue multisets checked for k=2 through 9")


def obstruction():
    def distance(t, period):
        return min(t % period, (-t) % period)

    s = F(4, 7)
    odd = [None] * 14
    largest = F(0)
    for k in range(19, 19 + 28 * 3):
        eps = k % 2
        a = (19 * k + 7) // 28
        m = (k - 7 * eps) // 2
        A, B = F(a + eps, k), F(a - eps, k)
        delta, rho = s * m / k, (2 * k * s) % 1
        require(s < B <= A < 3 * s / 2 and A + delta == B + s / 2)
        lower = k * s / 4
        for t in (A, B):
            eta = t - s
            require(ceil(2 * k * eta) - 2 * k * eta == rho)
            actual = F(0)
            for p in w(k, int(k * t)):
                y = F(p, 2 * k)
                require(distance(y + delta - B, s) == s / 2 - distance(y - A, s))
                actual += y - distance(y - t, s)
            expected = k * ((1 + 3 * s) * t - 2 * t**2 - 2 * s**2) - eta
            require(actual == expected - rho * (1 - rho) / (2 * k))
            lower += actual / 2
        offset = k * (F(23, 14) * h(k) - F(3, 28) - lower)
        v = a - F(19 * k, 28)
        require(offset == 2 * v**2 + v + F(89 * eps, 56) + rho * (1 - rho) / 2)
        require(offset < 2 and lower > F(11, 7) * h(k) > 3 * h(k) / 2)
        if eps:
            odd[(k % 28) // 2] = offset * 28
        else:
            require(offset <= F(1, 2))
        largest = max(largest, offset)
    require(odd == [53, 47, 45, 55, 45, 47, 53, 43, 49, 51, 41, 51, 49, 43])
    print("odd offsets times 28", *(str(z) for z in odd), "largest offset", largest)

    for k in (5, *range(7, 100)):
        m = k // 2
        W = w(k, m + 1)
        inc = sum(distance(v + m - 2 * m - 2, k) - distance(v - 2 * m - 2, k) for v in W)
        margin = 2 * sum(W) + inc - 6 * k * h(k)
        require(margin == (k - 4 if k % 2 else 2 * k - 12) and margin > 0)
    print("parity obstruction checked at k=5 and 7 through 99")


def signed_and_geometry():
    def deficient(k, a):
        return [F(a, k) - int(i < a) for i in range(k)]

    signed = [max(v, w / 2) for v, w in zip(deficient(7, 4), deficient(7, 2), strict=True)]
    require(sum(signed) == F(9, 7) < h(7) < sum(max(0, q) for q in signed) == 2)
    require(
        28 * F(4, 7) / 4
        + sum(
            F(wi, 56) - min((F(wi, 56) - F(3, 28)) % F(4, 7), (F(3, 28) - F(wi, 56)) % F(4, 7))
            for wi in w(28, 19)
        )
        == F(319, 28)
    )
    # In the separated example let e^2 be the indeterminate X. Rational
    # substitutions at distinct points test the factored derivative
    # after clearing its quadratic denominator (degree 1 in X).
    for X in (F(3), F(7), F(11)):
        for y in (F(0), F(1, 2), F(1), F(3, 2)):
            d = 1 - 2 * y + (1 + X) * y * y
            require(-d - 1 + (1 + X) * y == -(y - 1) * ((1 + X) * y - 2))
            if y == 1:
                require(d == X)
    print("Signed example, width-28 profile and boundary field identities passed")


def five_gaps():
    # Intervals are integer multiples of 1/N. Use twice each actual
    # coordinate, so the outer sites are at +/-sqrt(2+sqrt(2)).
    N = 10**10

    def sqrt_interval(a, b):
        return isqrt(a * N), isqrt(b * N) + 1

    def neg(x):
        return -x[1], -x[0]

    def distance(x, y):
        lo, hi = x[0] - y[1], x[1] - y[0]
        require(lo > 0 or hi < 0, "overlapping bracket", x, y)
        return (lo, hi) if lo > 0 else (-hi, -lo)

    def product_bound(x, y):
        return x[0] * y[0], x[1] * y[1]

    z = sqrt_interval(2 * N, 2 * N)
    a = sqrt_interval(2 * N + z[0], 2 * N + z[1])
    b = sqrt_interval(2 * N - z[1], 2 * N - z[0])
    sites = (neg(a), neg(b), b, a)
    x = ((-2 * N, -2 * N), neg(z), (0, 0), z, (2 * N, 2 * N))
    signs = []
    for left, right in zip(x[:-1], x[1:], strict=True):
        line = ""
        for u, v in zip(sites[:-1], sites[1:], strict=True):
            num = product_bound(distance(right, u), distance(left, v))
            den = product_bound(distance(left, u), distance(right, v))
            require(num[0] > den[1] or num[1] < den[0], "unresolved sign")
            line += "+" if num[0] > den[1] else "-"
        signs.append(line)
    require(signs == ["+--", "++-", "-++", "--+"], signs)
    # Check the degree-eight polynomial identity for 1-T4^2.
    for t in range(-4, 5):
        cheb = 8 * t**4 - 8 * t * t + 1
        require(1 - cheb**2 == 16 * t * t * (1 - t * t) * (2 * t * t - 1) ** 2)
    print("Five gaps and signs of the price differences", *signs)


if __name__ == "__main__":
    analytical_constants()
    discrete_checks()
    obstruction()
    signed_and_geometry()
    five_gaps()
    three()
    four()
    six()
    finite_envelopes()
