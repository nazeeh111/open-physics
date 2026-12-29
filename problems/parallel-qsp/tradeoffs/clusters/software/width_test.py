"""Independent exact checks and numerical norm tests for width.tex.

Run python3 -BSu software/width_test.py.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import floor, fsum, log, sqrt


def threshold(k):
    if k % 2:
        return F(k - 1, 4 * k)
    return {2: F(0), 4: F(1, 12), 6: F(1, 8)}.get(k, F(k - 4, 4 * k))


def affine(k):
    # A+B*z = 12 k^2 (Q_i(r/k) - H_k), z = k*(rho_k-rho).
    z = k * threshold(k)
    base = 12 * (k * k // 4)
    for r in range(1, k // 2 + 1):
        for index, (a, b) in enumerate(
            (
                (24 * k * r - 36 * r * r, 36 * r),
                (24 * k * r - 36 * r * r, 12 * (k - r)),
                (18 * k * r - 24 * r * r, 12 * (k - 2 * r)),
            ),
            start=1,
        ):
            intercept = a - b * z - base
            assert intercept.denominator == 1
            yield int(intercept), b, index, r


def hull(k):
    # Increasing slopes. Start points on the resulting upper envelope are exact.
    lines = {}
    for a, b, *_ in affine(k):
        lines[b] = max(lines.get(b, a), a)
    active = []
    for b, a in sorted(lines.items()):
        while active:
            last, c, d = active[-1]
            turn = F(c - a, b - d)
            if last is None or last < turn:
                break
            active.pop()
        active.append((turn if active else None, a, b))
    end = k * threshold(k)
    for (left, a, b), (right, *_) in zip(active, active[1:] + [(end, 0, 0)]):
        l, r = max(left or 0, 0), min(right, end)
        if l <= r:
            yield F(l), F(r), a, b


def envelope_checks(limit=512):
    total = 0
    for k in range(2, limit + 1):
        z = k * threshold(k)
        intervals = list(hull(k))
        assert intervals[0][0] == 0 and intervals[-1][1] == z
        assert max(a for a, *_ in affine(k)) == 0
        lo = F(4, 11) if k % 2 else F(1, 2)
        hi = (F(2) if k == 3 else F(4, 3)) if k % 2 else (F(2) if k >= 14 else F(5))
        point = F(0)
        for left, right, a, b in intervals:
            assert point == left
            point = right
            # For a linear piece minus a convex quadratic, minimum at an
            # endpoint, maximum at a clipped stationary point.
            for t in (left, right):
                assert a + b * t >= 12 * lo * t * (t + 1), (k, t, a, b)
            t = min(right, max(left, F(b, 24) / hi - F(1, 2)))
            assert a + b * t <= 12 * hi * t * (t + 1), (k, t, a, b)
            if k in (2, 3, 4, 6, 8) and left < right:
                assert a == 0 and b == {3: 24, 4: 36, 6: 48, 8: 60}[k]
            total += 1
    for k in (15, 17, 21, 77, 999):
        t = F(7, 4)
        ratio = max(a + b * t for a, b, *_ in affine(k)) / (12 * t * (t + 1))
        assert ratio == F(4, 11)
    for m in (1, 10, 10000):
        t = F(1, m)
        value = max(a + b * t for a, b, *_ in affine(8)) / (12 * t * (1 + t))
        assert value == F(5, 1 + t)
    print("Widths 2 through", limit, "active affine intervals checked", total)


def marked_types(k, r, left_min=(0, 0), right=None):
    """All endpoint-count tables modulo permutation of slots."""
    if right is None:
        right = k - r
    if k == 0:
        if r == right == 0:
            yield ()
        return
    for s in range(left_min[0], r // k + 1):
        start = left_min[1] if s == left_min[0] else 0
        for t in range(start, right + 1):
            if k == 1 and (s != r or t != right):
                continue
            for suffix in marked_types(k - 1, r - s, (s, t), right - t):
                yield ((s, t),) + suffix


def continuous(k, r, rho, tables):
    # Direct minimization of H. On [-rho,rho] each H is its minimum
    # plus the distance to its preferred interval. The only extra price
    # is the distance of zero to the sum of these intervals.
    a = F(r, k)
    pref = {}
    for s, t in {slot for row in tables for slot in row}:
        p, q = a - s, 1 - a - t
        center = (q - p) / 2

        def clip(x):
            return max(-rho, min(rho, x))

        lo, hi = clip(min(q, center)), clip(max(-p, center))
        value = max(p + lo, 0, q - lo)
        pref[s, t] = (lo, hi, value)
    best = None
    for row in tables:
        lows, highs, costs = zip(*(pref[z] for z in row))
        score = sum(costs) + max(0, sum(lows), -sum(highs))
        if best is None or score < best:
            best = score
    return best


def reported(k, r, rho):
    a = F(r, k)
    b = 1 - a
    d = min(rho, b)
    A, B = min(a, d), min(b - F(1, 2), d)
    return min(
        (r - e) * (b - d)
        + (k - r - e) * (a - A)
        + e * (b - B)
        + max(0, (k - r) * A - r * d - e * (A + B))
        for e in range(r + 1)
    )


def relaxation_checks():
    count = cases = 0
    for k in range(2, 10):
        for r in range(1, k // 2 + 1):
            tables = list(marked_types(k, r))
            last = None
            for rho in sorted(
                set(
                    [
                        F(0),
                        F(1, 24),
                        F(1, 12),
                        F(1, 8),
                        F(1, 6),
                        F(1, 5),
                        F(1, 4),
                        F(3, 8),
                        F(1, 2),
                        F(2, 3),
                        F(5, 4),
                        threshold(k),
                    ]
                )
            ):
                value = continuous(k, r, rho, tables)
                assert value == reported(k, r, rho)
                assert last is None or value <= last
                last = value
                if rho <= F(1, 4):
                    z = k * (threshold(k) - rho)
                    excess = max(a + b * z for a, b, _, j in affine(k) if j == r)
                    assert 12 * k * value == 12 * (k * k // 4) + excess
                count += len(tables)
                cases += 1
    print("Direct relaxations", cases, "endpoint tables including repeats", count)


def lognorm(roots, multiplicities):
    active = [(x, m) for x, m in zip(roots, multiplicities) if m]
    points = [x for x in (-1.0, 1.0) if all(z != x for z, _ in active)]
    for (lo, _), (hi, _) in zip(active, active[1:]):
        for _ in range(80):
            x = (lo + hi) / 2
            if x in (lo, hi):
                break
            if fsum(m / (x - z) for z, m in active) > 0:
                lo = x
            else:
                hi = x
        points.append((lo + hi) / 2)
    return max(fsum(m * log(abs(x - z)) for z, m in active) for x in points)


def finite(k, r, p, D):
    # Minimize actual log norms and the discrete peak model separately.
    ell = log(p)
    g = log(3 + 2 * sqrt(2))
    a, b = r / k, 1 - r / k
    lin = (b - a) * ell / (4 * p)
    disc = sqrt(lin * lin + 2 - ell / (2 * p))
    roots = [-1.0, (-lin - disc) / 2, (-lin + disc) / 2, 1.0]
    full = lognorm(roots, [r, k * p, k * p, k - r])
    q = 2 * p + 1
    choices = {}
    for s in range(r + 1):
        for t in range(k - r + 1):
            n = q - s - t
            limit = min(n, floor(2 * D))
            for h in range(-limit, limit + 1):
                if (n + h) % 2:
                    continue
                X = h * g / (2 * ell)
                counts = [s, (n - h) // 2, (n + h) // 2, t]
                choices[s, t, h] = (
                    lognorm(roots, counts) - full / k,
                    max(a - s + X, 0, b - t - X),
                )

    @lru_cache(None)
    def best(m, s, t, h):
        if m == 0:
            if s == t == h == 0:
                return 0.0, 0.0
            return float("inf"), float("inf")
        left = right = float("inf")
        for (x, y, z), (v, w) in choices.items():
            if x <= s and y <= t and abs(h - z) <= (m - 1) * floor(2 * D):
                P, Q = best(m - 1, s - x, t - y, h - z)
                left, right = min(left, v + P), min(right, w + Q)
        return left, right

    actual, discrete = best(k, r, k - r, 0)
    V = float(reported(k, r, F(g * D / ell))) if D >= 0.5 else 2 * r * b
    assert discrete + 1e-10 >= V
    assert discrete <= V + 2 * k * g / ell + 1e-10
    assert actual >= -1e-7
    return abs(actual - V * ell) / k


def numerical_checks():
    total = 0
    for p in (16, 128, 8192, 65536):
        errors = []
        for k in range(2, 7):
            for r in range(1, k // 2 + 1):
                for D in (0.0, 0.4999, 0.5, 0.9999, 1.0, 1.5, 3.0):
                    errors.append(finite(k, r, p, D))
        print("p", p, "maximum observed per-slot log error", max(errors))
        total += len(errors)
    print("Numerical minimizations", total)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    envelope_checks()
    relaxation_checks()
    numerical_checks()
