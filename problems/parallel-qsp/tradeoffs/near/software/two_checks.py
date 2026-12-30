"""Independent finite checks of two.tex using only integers."""

from collections import Counter
from functools import cache
from math import gcd


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def allocation(n, m, q):
    """Return triples (number of slots, size, minority count)."""
    k = (n + q - 1) // q
    c, r = divmod(m, k)
    s = k - r
    if k == 2:
        for d in range(n - q, q + 1):
            i = (m * d + n // 2) // n
            if abs(n * i - m * d) <= n - q:
                return "two", [(1, d, i), (1, n - d, m - i)]
        raise ArithmeticError("failed central interval")
    if r == 0 or n * (c + 1) <= q * m:
        rows = []
        for i, h in ((c, s), (c + 1, r)):
            d, f = divmod(n * i, m)
            rows.append((f, h, d, i))
        lifts = n - s * rows[0][2] - r * rows[1][2]
        chosen = []
        for _, h, d, i in sorted(rows, reverse=True):
            j = min(h, lifts)
            chosen.extend(((j, d + 1, i), (h - j, d, i)))
            lifts -= j
        return "proportional", chosen
    w, p = divmod(k * q - n, s)
    if not p or m * (q - w - 1) >= n * c:
        tag = "high only"
    elif p >= 2:
        tag = "several short"
    elif w:
        tag = "one short"
    else:
        tag = "one unit"
    return tag, [(r, q, c + 1), (s - p, q - w, c), (p, q - w - 1, c)]


def sizes(n, top):
    if n == 0:
        yield ()
        return
    for x in range(1, min(n, top) + 1):
        for rest in sizes(n - x, x):
            yield (x,) + rest


def all_caps(n, m):
    """Independently minimize nE for every width and cap.

    Enumerate all multisets of slot sizes. At a fixed multiset, take
    as many upper neighbors of the ideal minority counts as needed,
    in descending order of the remainders.
    """
    inf = n * n + 1
    table = [[inf] * (n + 1) for _ in range(n + 1)]
    for parts in sizes(n, n):
        frac = sorted(m * x % n for x in parts)
        up = sum(frac) // n
        v = sum(frac[: len(parts) - up])
        l, k = parts[0], len(parts)
        table[l][k] = min(table[l][k], v)
    for q in range(1, n):
        for k in range(1, n + 1):
            table[q][k] = min(table[q][k], table[q - 1][k], table[q][k - 1])
    return table


def cover(maximum):
    counters = Counter()
    for n in range(2, maximum + 1):
        for q in range(1, n):
            k = (n + q - 1) // q
            b = k // 2
            H = b * (n - b * q)
            for m in range(1, n // 2 + 1):
                label, rows = allocation(n, m, q)
                active = [(t, d, i) for t, d, i in rows if t]
                check(all(t > 0 and 0 <= i <= d <= q for t, d, i in active), ("row", n, q, m))
                check(sum(t for t, _, _ in active) == k, "slot total")
                check(sum(t * d for t, d, _ in active) == n, "degree")
                check(sum(t * i for t, _, i in active) == m, "inventory")
                cost = sum(t * max(0, n * i - m * d) for t, d, i in active)
                check(cost <= H, ("count bound", n, q, m, cost, H))
                if m <= b:
                    check(cost == m * (n - m * q), ("attainment", n, q, m))
                counters[label] += 1
    print("Count construction through n =", maximum, dict(counters))


@cache
def bracket(n, m):
    """Two-type scalar equation in z=exp(-F/n)."""
    s = n - m
    size = 1 << 44

    def sign(v):
        return (
            n**n
            * v ** (m * s)
            * (size**m + v**m) ** m
            * (size**s + v**s) ** s
            * size ** (m * s)
            - m**m * s**s * (size**n - v**n) ** n
        )

    l, h = 0, size
    while h - l > 1:
        z = (l + h) // 2
        if sign(z) <= 0:
            l = z
        else:
            h = z
    check(sign(l) <= 0 < sign(h) and l > 0, "root bounds")
    return l, h, size


def exhaustive(maximum):
    count = 0
    for n in range(2, maximum + 1):
        previous = 0
        for m in range(1, n // 2 + 1):
            l, h, _ = bracket(n, m)
            check(l > previous, ("monotonicity", n, m))
            previous = h
            opt = all_caps(n, m)
            for q in range(1, n):
                k = (n + q - 1) // q
                b = k // 2
                for slots in range(k, n + 1):
                    ans = opt[q][slots]
                    check(ans <= b * (n - b * q), ("cost", n, m, q, slots))
                    if m <= b:
                        check(ans == m * (n - m * q), ("singleton regime", n, m, q, slots))
                    if k == 2 and slots == 2:
                        ref = min(min(m * d % n, (-m * d) % n) for d in range(n - q, q + 1))
                        check(ans == ref, "two slots")
                    if ans == 0:
                        check(n // gcd(n, m) <= q, "proportional slot size")
                    count += 1
    print(count, "exact optimized multiplicity, cap and width comparisons through n =", maximum)


if __name__ == "__main__":
    exhaustive(23)
    cover(112)
