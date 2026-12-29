"""Independent exact tests of the overlap game. CPython standard library."""

from fractions import Fraction as Q
from itertools import product
from random import Random


def need(ok, label):
    if not ok:
        raise ArithmeticError(label)


def G(k):
    t = (k + 1) // 4
    return Q((k - t) * ((k + 2 * t) ** 2 - k % 2), 4 * k * (k + 2 * t))


def entry(k, a, b, p, q):
    A = a + b
    B = k - a + b
    d = A + B
    e = max(0, min(d * b, a * B - A * (k - A)))
    # Both prices are expressed in units 1/(k*d).
    x = A * ((k - A) * d + e)
    y = B * (a * d - e)
    z = max(x, y)
    need(z == max(A * (k - A) * d, B * (k - B) * d, (k - b) * A * B), "clipped crossing")
    need(z * q <= k * d * p, "upper price")
    lo, r = divmod(e, d)
    hi = lo + int(r != 0)
    need(0 <= lo <= hi <= b, "adjacent support")
    need(A * ((d - r) * (k - A + lo) + r * (k - A + hi)) == x, "first mixture")
    need(B * ((d - r) * (a - lo) + r * (a - hi)) == y, "second mixture")
    if k >= 4:
        need(400 * q * max(e, b * d - e) <= d * (400 * p - k * q), "unadjusted gap")
    if k >= 3:
        # The largest allowed correction. Scores are affine in the size
        # of the correction, so the two endpoints test the whole interval.
        scale = 256 * d
        eps = k * d
        for H, score, slope in ((e, x, A), (b * d - e, y, B)):
            opposite = b * d - H
            if 4 * H > k * d:
                new = 256 * H - eps
                price = 256 * score - slope * eps
                need(
                    1024 * q * price <= k * scale * (1024 * p - k * q),
                    "adjusted saving",
                )
            else:
                increment = eps if 4 * opposite > k * d else 0
                new = 256 * H + increment
                price = 256 * score + slope * increment
                need(256 * q * new <= scale * (256 * p - k * q), "other transfer")
                need(q * price <= k * (scale * p + q * eps), "other price")
            need(0 <= new <= scale * b, "transfer bounds")
    return z * q == k * d * p


def grids():
    count = 0
    for k in range(2, 101):
        g = G(k)
        if k >= 3:
            need(g - Q(k * k // 4, k) >= Q(k, 48), "h gap")
        seen = []
        for b in range(k // 2 + 1):
            best = False
            for a in range(b, k - b + 1):
                count += 1
                best |= entry(k, a, b, g.numerator, g.denominator)
            if best:
                seen.append(b)
        t = (k + 1) // 4
        need(seen == [t] + ([t + 1] if k % 4 == 2 else []), "maximizing b")
        need(entry(k, (k + 1) // 2, t, g.numerator, g.denominator), "witness")
    print("residue pairs", count, "including 99 closed-form maxima and all ties")
    rng = Random(146)
    total = 0
    for power in (16, 62, 127, 256, 1024):
        for offset in range(4):
            k = 2**power + offset
            g = G(k)
            need(
                entry(k, (k + 1) // 2, (k + 1) // 4, g.numerator, g.denominator),
                "large witness",
            )
            for _ in range(15):
                b = rng.randrange(k // 2 + 1)
                a = rng.randrange(b, k - b + 1)
                entry(k, a, b, g.numerator, g.denominator)
                total += 1
    print("additional large-width pairs", total, "and 20 maxima")


def parity():
    count = 0
    for k, bound in ((2, 5), (3, 3), (4, 2)):
        groups = [[] for _ in range(k + 1)]
        for row in product(range(-bound, bound + 1), repeat=k):
            if 0 <= sum(row) <= k:
                groups[sum(row)].append(row)
        for b in range(k // 2 + 1):
            for a in range(b, k - b + 1):
                for X, Y in product(groups[a], groups[b]):
                    plus = [k * (x + y) - a - b for x, y in zip(X, Y, strict=True)]
                    minus = [k * (x - y) - a + b for x, y in zip(X, Y, strict=True)]
                    o = sum((x + y) % 2 for x, y in zip(X, Y, strict=True))
                    e = (a + b - max(a - b, min(a + b, o))) // 2
                    need(0 <= e <= b, "common parity")
                    need(
                        sum(max(x, 0) for x in plus) >= (a + b) * (k - a - b + e),
                        "sum price",
                    )
                    need(
                        sum(max(x, 0) for x in minus) >= (k - a + b) * (a - e),
                        "difference price",
                    )
                    # Endpoint slopes 11,10. The two linear combinations
                    # must hold before taking a maximum or expectation.
                    p = sum(abs(21 * x + y) for x, y in zip(plus, minus, strict=True))
                    n = sum(abs(21 * y + x) for x, y in zip(plus, minus, strict=True))
                    need(440 * sum(map(abs, plus)) <= 21 * p + n, "dual plus")
                    need(440 * sum(map(abs, minus)) <= 21 * n + p, "dual minus")
                    count += 1
    print("unrestricted signed pairs with parity and both dual checks", count)


def hinge():
    count = 0
    for k in range(2, 17):
        for x, y in product(range(k), repeat=2):
            for e in range(max(0, x + y - k), min(x, y) + 1):
                for sign in (1, -1):
                    shift = x + y - k if x + y > k else 0
                    H = e - shift if sign == 1 else min(x, y) - e
                    f, r = divmod(x + sign * y, k)
                    values = [
                        (0, k - x - y + e),
                        (1, x - e),
                        (sign, y - e),
                        (1 + sign, e),
                    ]
                    for slope, offset in (
                        (1, 0),
                        (-1, 1),
                        (5, -4),
                        (-7, 5),
                        (3, -1),
                        (-2, -1),
                    ):

                        def term(v, s=slope, t=offset):
                            return max(0, t + s * v)

                        gap = (
                            sum(num * term(v) for v, num in values)
                            - (k - r) * term(f)
                            - r * term(f + 1)
                        )
                        need(0 <= gap <= H * abs(slope), "transfer hinge")
                        count += 1
    print("hinges before residue normalization", count)


def three():
    # For an overlap rule depending only on the normalized residues,
    # compare the small and logarithmically growing families at J/L=x.
    for i in range(1001):
        x = Q(i, 10000)
        heavy = 4 * (1 - x) / (5 - 2 * x)
        other = Q(2, 3) * (2 - heavy)
        need(heavy == other * (1 - x), "residue-only crossing")
        need(
            heavy >= Q(2, 3) and other >= Q(4, 5) and heavy - (1 - heavy) > Q(1, 3),
            "residue-only slack",
        )
        need(
            heavy == Q(4, 5) - Q(12, 25) * x - Q(24, 25) * x * x / (5 - 2 * x),
            "series remainder",
        )
        s = G(3)
        for f in (Q(0), Q(1, 3), Q(1)):
            W = x * f
            U = 1 - x + W
            H = s - s * W / U
            need(H >= Q(2, 3) and H * U == s * (1 - x), "inventory correction")
            need(1 - H <= s - Q(3, 400), "unaffected sign")
    print("three-slot correction checks", 3003, "residue-only comparisons", 1001)


if __name__ == "__main__":
    grids()
    parity()
    hinge()
    three()
