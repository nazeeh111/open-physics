"""Exact endpoint checks on real and moving complex sites, standard library."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import ceil, floor

from grid import need


def atanh_ticks(x):
    # For 1 <= x <= 2, ln(x) = twice atanh((x-1)/(x+1)).
    # Truncate in integer units. The omitted tail is below one tick.
    unit = 1 << 200
    v = (x - 1) / (x + 1)
    lo = floor(unit * v)
    hi = lo + 1
    vl = lo * lo // unit
    vh = ceil(Q(hi * hi, unit))
    a = b = 0
    for i in range(1, 201, 2):
        a += 2 * lo // i
        b += ceil(Q(2 * hi, i))
        lo = lo * vl // unit
        hi = ceil(Q(hi * vh, unit))
    return Q(a, unit), Q(b + 1, unit)


def logarithm(x):
    e = x.numerator.bit_length() - x.denominator.bit_length()
    r = x / (Q(2) ** e)
    if r < 1:
        r *= 2
        e -= 1
    need(1 <= r <= 2 and e >= 0, "log input")
    a, b = atanh_ticks(r)
    l, h = atanh_ticks(Q(2))
    return a + e * l, b + e * h


def signed():
    count = 0
    for power in (32, 68, 200, 1024, 32768):
        q = 2**power
        L, l = logarithm(Q(2 * q))
        J, j = logarithm(L)[0], logarithm(l)[1]
        m = ceil(4 * L)
        need(m == ceil(4 * l), "exact ceiling")
        low, high = L - j - 11, l - J - 11
        need(low > 1 and high - low < Q(1, 2**150), "price interval")
        # |d0| <= 1/8 gives |z0| <= 1/8. With |di| <= L-J-9
        # the smaller endpoint distance is at least exp(9) L/(2q).
        need(2 * (high + 1) * (m + 1) * 8 < q, "filling site")
        need(2**9 > 200 and 2 * 14 * q <= 100 * (q - 14 * l), "endpoint monotonicity")
        for k in [*range(3, 41), 2**60 + 3, 2**121 + 1]:
            a, b = (k + 1) // 2, (k + 1) // 4
            mu, nu = Q(m * k + a, k), Q(m * k + b, k)
            for sign in (1, -1):
                N, r = divmod(k * (mu + sign * nu), k)
                base = 0
                fractional = 0
                for j0, num in ((N, k - r), (N + 1, r)):
                    if not num:
                        continue
                    slope = mu + sign * nu - j0
                    x1, x2 = sorted((mu + low * slope, mu + high * slope))
                    need(floor(x1) == floor(x2), "count rounding")
                    base += num * floor(x1)
                    fractional += num * (x1 != floor(x1) or x1 != x2)
                    for x in (floor(x1), ceil(x2)):
                        y = sign * (j0 - x)
                        need(
                            0 <= x <= 7 * L and 0 <= y <= 7 * L and x + y <= q,
                            "comparator counts",
                        )
                        for B in (low, high):
                            need(
                                abs((B + 1) * (x - mu) + sign * B * (y - nu)) <= 1,
                                "imbalance",
                            )
                need(base <= mu * k <= base + fractional, "total-preserving rounding")
                count += 1
    print("signed comparator checks", count)


def optimal(k, m, n, price):
    """Minimize the exact sum of endpoint excesses by integer partition."""

    @lru_cache(None)
    def cost(j, x, y):
        if j == 1:
            return price[x][y]
        return min(
            price[r][s] + cost(j - 1, x - r, y - s) for r in range(x + 1) for s in range(y + 1)
        )

    return cost(k, m, n)


def placements():
    # All log ratios below are in units ln(2). A nonzero integer r
    # specifies z=(1-i*2**r)/(1+i*2**r), of signed log ratio r.
    # A zero r specifies the escaping imaginary point i*q**3.
    comparisons = instances = 0
    for power in (24, 73, 211):
        q = 1 << power
        for k in (2, 3, 4, 7):
            for m, n in ((1, 1), (k - 1, 1), (k + 1, k - 1), (2 * k - 1, k + 1)):
                for A, B in (
                    (power - 13, power - 14),
                    (power - 13, 13 - power),
                    (power - 15, 0),
                ):
                    # The real filling site uses r0= -(A*m+B*n)/(k*q-m-n).
                    # Every table has at most m+n minority copies per slot.
                    # The half-interval comparison therefore holds for all tables.
                    denom = k * q - m - n
                    r0 = -A * m - B * n
                    need(8 * abs(r0) < denom, "central real site")
                    need(
                        (m + n) * (1 << max(abs(A), abs(B))) * 2 <= q - m - n,
                        "all-row maxima",
                    )
                    for r in (A, B):
                        x = Q(2) ** r
                        if not r:
                            z, w = Q(0), Q(q**3)
                        else:
                            z, w = (1 - x * x) / (1 + x * x), -2 * x / (1 + x * x)
                        left = (1 + z) ** 2 + w * w
                        right = (1 - z) ** 2 + w * w
                        need(
                            right == x * x * left
                            and min(left, right) >= Q(1, 1 << (2 * abs(r))),
                            "complex site",
                        )
                    U, V = denom * A - r0, denom * B - r0
                    need(U > 0 and (V >= 0) == (B >= 0), "orientation")
                    price = [
                        [max(0, r0 * q + U * x + V * y) for y in range(n + 1)]
                        for x in range(m + 1)
                    ]
                    best = optimal(k, m, n, price)
                    instances += 1
                    left, right = m % k, n % k
                    low = max(0, left + right - k)
                    high = min(left, right)
                    for e in range(low, high + 1):
                        h = k * k // 4
                        sign = 1 if B >= 0 else -1
                        H = e - low if sign == 1 else high - e
                        cost = score = 0
                        for i, j, mult in (
                            (1, 1, e),
                            (1, 0, left - e),
                            (0, 1, right - e),
                            (0, 0, k - left - right + e),
                        ):
                            x = m // k + i
                            y = n // k + j
                            cost += mult * price[x][y]
                            score += mult * max(0, k * x - m + sign * (k * y - n))
                        need(cost >= best, "optimum")
                        need(
                            k * cost <= min(U, abs(V)) * score + abs(U - abs(V)) * h,
                            "raw price",
                        )
                        need(
                            cost - best <= U * H + 4 * n * abs(U - sign * V),
                            "transfer bound",
                        )
                        comparisons += 1
    print("exact moving complex optima", instances, "binary tables", comparisons)


def reduced():
    # A remote imaginary filling site, with real sites at both endpoints.
    # Its total variation per row is <= q/(2*q**6). Drop it for this
    # rational check, then restore at a cost below 1 per row.
    total = 0
    for k in (2, 3, 4, 5, 7):
        for m, n in product(range(1, 2 * k), repeat=2):
            if m < n:
                continue
            q = 1 << 40
            h = k * k // 4
            for e in range(max(0, m % k + n % k - k), min(m % k, n % k) + 1):
                ratio = Q((m + n) ** (m + n), m**m * n**n)
                for j in range(k):
                    x = m // k + (j < m % k)
                    y = n // k + (j < e or m % k <= j < m % k + n % k - e)
                    ratio *= Q(x**x * y**y, (x + y) ** (x + y))
                need(
                    1 <= ratio and ratio**k * (k + n) ** h <= (2 * q * k) ** h,
                    "low-slope log comparison",
                )
                total += 1
    print("low-slope comparisons", total)


if __name__ == "__main__":
    signed()
    placements()
    reduced()
