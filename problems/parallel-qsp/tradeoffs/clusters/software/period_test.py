#!/usr/bin/env python3
"""Independent discrete and norm checks for period.tex and transfer.tex.

The integer grids use a rational surrogate for log constants. Finite full
searches evaluate actual log norms numerically for every possible slot.
Large tests use Decimal endpoint coordinates and exact integer group counts.
"""

from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd, inf, log, sqrt

S = 10**12
L = round(log(2) * S)
U = S + 2 * L
G = round(log(3 + 2 * sqrt(2)) * S)
assert 0 < G - (U - L) < G / 16


def value(k, r, X, M):
    """Return k*r*(k-r)*J_M, with X=r*(k-r)*ell, in scaled log units."""

    def term(d):
        i, h = divmod(M, d)

        def knot(j):
            y = k * d * G * j - X
            return max(k * d * L - y, 0, y - k * d * U)

        return (d - h) * knot(i) + h * knot(i + 1)

    n = k - r
    return n * term(r) + r * term(n)


def optimize(k, r, X):
    # Brute force every integer M in a box containing all knots where a
    # term departs from its affine tail. Verify both tails independently.
    c = X // (k * G)
    lo, hi = c - 2 * k, c + 3 * k
    outside = 2 * k * r * (k - r) * G
    assert value(k, r, X, lo - 1) - value(k, r, X, lo) == outside
    assert value(k, r, X, hi + 1) - value(k, r, X, hi) == outside
    return min((value(k, r, X, m), m) for m in range(lo, hi + 1))


def check_envelope():
    samples = 0
    for k in range(2, 23):
        for r in range(1, k // 2 + 1):
            n = k - r
            d = gcd(r, n)
            Q = k // d
            B = n * L - r * U
            phase = k * G * r * n // d
            fac = k * r * n
            Xmin = (-k * n * L) % phase
            low = max(B, 0) * fac
            if r == n:
                Xmax = (k * r * (G - L - U) // 2) % phase
                high = k * (G - U + L) * fac // 2
            else:
                high, j = max(
                    (fac * d * j * (G * (k - d * j) + B) // k, j) for j in range(Q + 1)
                )
                i = 0 if n == d else (-j * pow(r // d, -1, n // d)) % (n // d)
                Xmax = (r * (k * i * G + d * j * G - B - k * U)) % phase
            assert optimize(k, r, Xmin)[0] == low
            assert optimize(k, r, Xmax)[0] == high
            assert low < high
            for X in [Xmin, Xmax, *[phase * j // 31 for j in range(31)]]:
                y, m = optimize(k, r, X)
                assert low <= y <= high
                assert value(k, r, X + phase, m + r * n // d) == y
                samples += 1
    print("exact phase extrema and bounds", samples)


@lru_cache(None)
def patterns(k, r, n, limit, low=(0, 0)):
    """All multisets of endpoint pairs with given totals and row capacity."""
    if k == 0:
        return ((),) if r == n == 0 else ()
    rows = []
    for s, t in product(range(r + 1), range(n + 1)):
        if (s, t) < low or s + t > limit or s * k > r:
            continue
        if s * k == r and t * k > n:
            continue
        for tail in patterns(k - 1, r - s, n - t, limit, (s, t)):
            rows.append(((s, t),) + tail)
    return tuple(rows)


def allocate(rows, J, curve, capacity=None):
    """Convex integer resource allocation with the prescribed parity offsets."""
    start = value0 = 0
    increments = []
    for s, t in rows:
        h = J if capacity is None else min(J, capacity - s - t)
        h -= (h - (1 - s - t)) % 2
        if h < 0:
            return inf
        row = [curve(s, t, j) for j in range(-h, h + 1, 2)]
        start += h
        value0 += row[0]
        diff = [b - a for a, b in zip(row, row[1:])]
        assert all(
            u <= v + (1e-9 if isinstance(u, float) else 0) for u, v in zip(diff, diff[1:])
        )
        increments.extend(diff)
    assert not start % 2
    return value0 + sum(sorted(increments)[: start // 2])


def relaxed(k, r, ell, J, g):
    """Exact minimum of the printed relaxed expression multiplied by 2k."""
    n = k - r
    if J == 0:
        return 4 * r * n * ell
    d = min(2 * n * ell, k * g * J)
    a = min(2 * r * ell, d)
    b = min((k - 2 * r) * ell, d)
    return min(
        (r - e) * (2 * n * ell - d)
        + (n - e) * (2 * r * ell - a)
        + e * (2 * n * ell - b)
        + max(0, n * a - r * d - e * (a + b))
        for e in range(r + 1)
    )


def check_integer():
    checked = 0
    budgets = 0
    for k in range(2, 9):
        for r in range(1, k // 2 + 1):
            n = k - r
            layouts = patterns(k, r, n, k)
            for ell in (4 * G, 5 * G + 37, 7 * G + 3 * S, 10 * G):

                def W(s, t, j, k=k, r=r, n=n, ell=ell):
                    return max(
                        G * k * j - 2 * ((k * s - r) * ell + k * (s * U - t * L)),
                        2 * ((n - k * t) * ell - k * (t * U - s * L)) - G * k * j,
                        0,
                    )

                expected, _ = optimize(k, r, r * n * ell)
                vals = [allocate(rows, 32, W) for rows in layouts]
                assert min(vals) * r * n == 2 * expected
                checked += len(vals)

                def H(s, t, j, k=k, r=r, n=n, ell=ell):
                    return max(
                        2 * (r - k * s) * ell + G * k * j, 2 * (n - k * t) * ell - G * k * j, 0
                    )

                for J in (0, 1, 2, 3, 4, 7, 10, 17, 32):
                    actual = min(allocate(rows, J, H) for rows in layouts)
                    opt = relaxed(k, r, ell, J, G)
                    assert opt <= actual <= opt + 4 * k * k * G
                    budgets += 1
    print("exact endpoint patterns", checked, "parity budgets", budgets)


def constants(a):
    l = log(2)
    b = 1 - a
    return max(a * log(a / 4) - a + b * l, 0, b * log(b / 4) - b + a * l)


def finite(k, r, p):
    # Enumerate all possible per-slot multiplicities at the four actual roots.
    # The row log norm is convex in signed imbalance, so sorting the increments
    # optimizes over all assignments having the given endpoint pattern.
    n = k - r
    q = 2 * p + 1
    ell = log(p)
    eps = ell / p
    slope = (n - r) * eps / (4 * k)
    span = sqrt(slope * slope + 2 - eps / 2)
    sites = (-1.0, (-slope - span) / 2, (-slope + span) / 2, 1.0)

    def norm(s, u, v, t):
        active = [(x, count) for x, count in zip(sites, (s, u, v, t)) if count]
        points = ([] if s else [-1.0]) + ([] if t else [1.0])
        for (left, _), (right, _) in zip(active, active[1:]):
            # Opposite signs and a strictly decreasing log derivative.
            for _ in range(43):
                x = (left + right) / 2
                if sum(a / (x - b) for b, a in active) > 0:
                    left = x
                else:
                    right = x
            points.append((left + right) / 2)
        return max(sum(a * log(abs(x - b)) for b, a in active) for x in points)

    @lru_cache(None)
    def row(s, t, j):
        u, v = (q - s - t - j) // 2, (q - s - t + j) // 2
        assert min(u, v) >= 0 and s + t + u + v == q and v - u == j
        return norm(s, u, v, t)

    layouts = patterns(k, r, n, q)
    full = norm(r, k * p, k * p, n)
    g = log(3 + 2 * sqrt(2))
    for J in (0, 1, 2, 3, 6, q):
        cost = min(allocate(rows, J, row, q) for rows in layouts) - full
        transfer = relaxed(k, r, ell, J, g) / (2 * k)
        assert cost >= -1e-9 and abs(cost - transfer) < 8 * k
    target = optimize(k, r, r * n * round(ell * S))[0] / (k * r * n * S) - k * constants(r / k)
    print(
        f"actual optimization k={k} r={r} p={p} layouts={len(layouts)} "
        f"log ratio={cost:.7f} model={target:.7f} scaled error={(cost - target) * p / (k * ell**2):.5f}"
    )


def large(k, r, p):
    """Large witness. Keep endpoint distances accurate even when r/k is tiny."""
    with localcontext() as ctx:
        digits = len(str(p))
        ctx.prec = 2 * digits + 45 + len(str(k)) - len(str(r))
        n = k - r
        a, b = D(r) / k, D(n) / k
        ell, lg = D(p).ln(), D(2).ln()
        up = 1 + 2 * lg
        g = (3 + 2 * D(2).sqrt()).ln()
        eps = ell / p
        slope = (b - a) * eps / 4
        span = (slope * slope + 2 - eps / 2).sqrt()
        left, right = (-slope - span) / 2, (-slope + span) / 2

        def zero(f, lo, hi):
            for _ in range(2 * ctx.prec + 30):
                x = (lo + hi) / 2
                if f(x) > 0:
                    lo = x
                else:
                    hi = x
            return (lo + hi) / 2

        def top(s, t, theta):
            u, v = D(p) - theta, D(p) + theta

            def side(s, t, x, z, u, v):
                def deriv(y):
                    return s / y - t / (2 - y) - u / (x - y) - v / (z - y)

                if s:
                    assert deriv(s / p) < 0
                    y = zero(deriv, D(0), s / p)
                    first = s * y.ln()
                else:
                    first = y = D(0)
                return first + t * (2 - y).ln() + u * (x - y).ln() + v * (z - y).ln()

            def deriv(x):
                return s / (1 + x) - t / (1 - x) + u / (x - left) - v / (right - x)

            x = zero(deriv, left, right)
            return max(
                side(s, t, 1 + left, 1 + right, u, v),
                side(t, s, 1 - right, 1 - left, v, u),
                s * (1 + x).ln()
                + t * (1 - x).ln()
                + u * (x - left).ln()
                + v * (right - x).ln(),
            )

        # Compute the integer total from the finite knot set, in rational
        # arithmetic on the Decimal constants so k can exceed the precision.
        h, l, u, gg = map(F, (ell, lg, up, g))
        knots = set()
        for d in (r, n):
            x = (k - d) * h / k
            for z in (l + x, u + x):
                j = z // gg
                knots.update((d * j, d * (j + 1)))

        def interpoland(d, m):
            y = gg * m - (k - d) * h / k
            return max(l - y, F(0), y - u)

        def group(d, m):
            j, e = divmod(m, d)
            return (d - e) * interpoland(d, j) + e * interpoland(d, j + 1)

        value, M = min(
            (group(r, m) + group(n, m), m)
            for m in knots
            if abs(m - r * n * h / (k * gg)) <= 3 * r
        )
        cost = D(0)
        for d, sign in ((r, 1), (n, -1)):
            j, e = divmod(M, d)
            for theta, count in ((j, d - e), (j + 1, e)):
                if count:
                    assert abs(theta) <= ell / g + 4
                    cost += D(count) / k * top(D(sign == 1), D(sign == -1), sign * theta)
        full = top(a, b, 0)
        cstar = max(a * (a / 4).ln() - a + b * lg, b * (b / 4).ln() - b + a * lg, D(0))
        target = D(value.numerator) / (value.denominator * k) - cstar
        factor = D(p) / ell**2
        full_error = (full + p * lg + ell / 4 - cstar) * factor
        err = (cost - full - target) * factor
        assert abs(full_error) < 1 and abs(err) < 5
        print(
            f"large k digits={len(str(k))} p digits={digits} r/k={a:.2E} "
            f"scaled full error={full_error:.6f} scaled witness error={err:.6E}"
        )
        return cost - full, target, err


def phases():
    with localcontext() as ctx:
        ctx.prec = 180
        g = (3 + 2 * D(2).sqrt()).ln()
        L = D(2).ln()
        upper = g - 1 - L
        for j in (10, 25, 45):
            p = round((2 * g * j).exp())
            per_slot, target, scaled = large(2, 1, p)
            cost = 2 * per_slot
            assert target == 0
            c = (D("0.5") - D(p).ln() / (8 * p)).sqrt()
            formula = 2 * (1 + j - c / 2) ** 2 / p
            assert abs(cost - formula) * p < D("1e-8")
            print(
                f"minimum phase j={j} log ratio={cost:.5E} "
                f"sharp factor={scaled:.7f} limiting factor={1 / (4 * g * g):.7f}"
            )
            p = round((2 * g * j + g - 1 - 3 * L).exp())
            per_slot, target, _ = large(2, 1, p)
            cost = 2 * per_slot
            assert abs(2 * target - upper) < D(2) / p
            assert abs(cost - upper) < D("1e-9")
            print(f"maximum phase j={j} ratio={cost.exp():.12f}")


if not __debug__:
    raise RuntimeError("Run the independent checks without -O.")


if __name__ == "__main__":
    check_envelope()
    check_integer()
    for k, r, p in (
        (2, 1, 64),
        (3, 1, 127),
        (4, 2, 32),
        (5, 2, 63),
        (6, 1, 48),
        (9, 1, 96),
        (12, 3, 3),
    ):
        finite(k, r, p)
    for d in (8, 24, 64):
        for k, r in (
            (2, 1),
            (10**400 + 21, 1),
            (10**400 + 27, 10**399),
            (10**420 + 77, 10**420 // 3 + 5),
        ):
            large(k, r, 10**d + 13)
    phases()
