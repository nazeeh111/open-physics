"""Independent exact arithmetic check of the two-location formula.
No optimization or polynomial package required.
"""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache


def check(test, *ctx):
    if not test:
        raise ArithmeticError(*ctx)


def lower(n, q, m):
    # Compute nE by a count dynamic program, without triangular certificates.
    @lru_cache(None)
    def dp(N, M, K):
        if N == 0:
            return 0
        if N <= q and M * n == m * N:
            return 0
        low_d = max(0, N - (K - 1) * q)
        ans = n * n
        for d in range(low_d, min(q, N) + 1):
            for i in range(max(0, d - (N - M)), min(M, d) + 1):
                ans = min(ans, max(0, n * i - m * d) + dp(N - d, M - i, K - 1))
        return ans

    return dp


def H(n, q):
    J = (n + q - 1) // q
    b = J // 2
    return b * (n - b * q)


def candidate(n, q, m, counts):
    J = (n + q - 1) // q
    c, r = divmod(m, J)
    s = J - r
    if J == 2:
        a = n - q
        d = min(range(a, n - a + 1), key=lambda v: min((m * v) % n, (-m * v) % n))
        i = (2 * m * d + n) // (2 * n)
        rows = [(d, i), (n - d, m - i)]
        counts["two"] += 1
    elif n * (c + int(r > 0)) <= m * q:
        v = [c + 1] * r + [c] * s
        sizes = [n * i // m for i in v]
        extra = n - sum(sizes)
        for j in sorted(range(J), key=lambda j: -(n * v[j] % m))[:extra]:
            sizes[j] += 1
        rows = list(zip(sizes, v, strict=True))
        counts["rounded"] += 1
    else:
        check(r > 0, n, q, m)
        w, p = divmod(J * q - n, s)
        rows = [(q, c + 1)] * r + [(q - w - 1, c)] * p + [(q - w, c)] * (s - p)
        if p > 0 and n * c > m * (q - w - 1):
            check((s - p) * (m * (q - w) - n * c) * J == (s - p) * (r * n + m * (p - r * w)))
            key = "short-p2" if p >= 2 else "short-p1w" if w >= 1 else "short-p1"
            counts[key] += 1
        else:
            counts["no additional positives"] += 1
    check(len(rows) == J and all(0 <= i <= d <= q for d, i in rows), n, q, m, rows)
    check(sum(i for d, i in rows) == m and sum(d for d, i in rows) == n)
    value = sum(max(0, n * i - m * d) for d, i in rows)
    check(value <= H(n, q), n, q, m, value, H(n, q))
    if m <= J // 2:
        check(value == m * (n - m * q), n, q, m, rows)
    return value


def roots(n, m):
    # w=exp(-F/n), so d=w^m and c=w^(n-m) in the fixed pair.
    s = n - m

    def signed(w):
        return (
            n**n * w ** (m * s) * (1 + w**m) ** m * (1 + w**s) ** s
            - m**m * s**s * (1 - w**n) ** n
        )

    a, b = F(0), F(1)
    for _ in range(33):
        mid = (a + b) / 2
        if signed(mid) < 0:
            a = mid
        else:
            b = mid
    check(0 < a < b < 1 and signed(a) < 0 <= signed(b))
    return a, b


def analytic():
    slots = rows = excluded = cases = 0
    for n in range(2, 17):
        levels = {m: roots(n, m) for m in range(1, n // 2 + 1)}
        for m, (a, b) in levels.items():
            if m > 1:
                check(levels[m - 1][1] < a, n, m)
            # For every slot, demonstrate that the additional interior
            # peak is strictly smaller unless its type ratio is identical.
            c, d = a ** (n - m), a**m
            for size in range(1, n + 1):
                for i in range(max(0, size - n + m), min(m, size) + 1):
                    j = size - i
                    if i * n == m * size:
                        continue
                    interior = (
                        F(i**i * j**j, size**size)
                        * (1 - c * d) ** size
                        / ((1 + d) ** i * (1 + c) ** j)
                    )
                    ends = max(c**i, d**j)
                    check(ends > interior, n, m, size, i)
                    rows += 1
        for q in range(1, n):
            J = (n + q - 1) // q
            h = H(n, q)
            for m, (a, b) in levels.items():
                solve = lower(n, q, m)
                for k in range(J, J + 4):
                    optimum = solve(n, m, k)
                    check(0 <= optimum <= h, n, q, m, k, optimum, h)
                    if m <= J // 2:
                        check(optimum == m * (n - m * q))
                    else:
                        check(a**optimum > levels[J // 2][1] ** h, n, m, q, k)
                        excluded += 1
                    slots += 1
            cases += 1
    print(
        "Extremal power comparisons, cap pairs",
        cases,
        "independent DP minima",
        slots,
        "strict exclusions",
        excluded,
        "slot comparisons",
        rows,
    )


if __name__ == "__main__":
    counts = Counter()
    for q in range(1, 32):
        for n in range(q + 1, 15 * q + 1):
            for m in range(1, n // 2 + 1):
                candidate(n, q, m, counts)
    print("Count proof", sum(counts.values()), dict(counts))
    analytic()
