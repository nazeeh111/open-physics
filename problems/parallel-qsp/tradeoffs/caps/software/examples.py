"""Numerical checks of the two lower families. Standard library, Python 3.11+.

Integer counts, totals and the cap are enforced exactly. Decimal log norms,
test heights and cancellation residuals are diagnostics without certification.
This program checks particular assignments, not optimality over all assignments.
"""

from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as F
from math import ceil, floor, isqrt

if not __debug__:
    raise RuntimeError("Run without -O to enable all checks")


def dec(a):
    return D(a.numerator) / a.denominator if isinstance(a, F) else D(a)


def T(d):
    if d == 0:
        return F(0)
    p = max(2, isqrt(floor(1 / d)))
    return max(d, p * d / (1 + p * p * d), (p + 1) * d / (1 + (p + 1) ** 2 * d))


def dstar():
    x = D("0.28")
    for _ in range(14):
        x -= x * (1 + x + x.ln()) / (1 + x)
    return x


def dot(row, logs):
    return sum(n * x for n, x in zip(row, logs) if n)


def values(z0, zp, zm, im):
    def logvec(t):
        return (
            abs(t - z0).ln(),
            ((t - zp) ** 2 + im * im).ln() / 2,
            abs(t - zm).ln(),
            abs(t - 1).ln() if t != 1 else D("-Infinity"),
        )

    return logvec


def optimize(sites, tests, counts, brackets=None):
    """Bracket all the critical points and refine maxima by safeguarded Newton."""
    z0, zp, zm, im = sites
    a, b, c, e = counts
    assert min(a, b, c) > 0
    S0, S1, R0, R1 = tests

    def derivatives(x):
        p, q, r = x - z0, x - zp, x - zm
        v = q * q + im * im
        d1 = a / p + b * q / v + c / r
        d2 = -a / (p * p) + b * (im * im - q * q) / (v * v) - c / (r * r)
        if e:
            d1 += e / (x - 1)
            d2 -= e / (x - 1) ** 2
        return d1, d2

    def refine(left, right, x):
        assert left < x < right
        for _ in range(120):
            v, w = derivatives(x)
            if w < 0 and v * v < D("1e-44") * (-w):
                return x
            if v > 0:
                left = x
            else:
                right = x
            y = x - v / w if w else x
            x = y if left < y < right else (left + right) / 2
        raise ArithmeticError("Stationary point did not converge.")

    candidates = [D(-1), refine(zm, z0, S1)]
    if im:
        lo, hi = brackets
        assert z0 < lo < hi < 1 and derivatives(lo)[0] < 0 < derivatives(hi)[0]
        # The missing critical point (lo,hi) is a minimum. The cleared
        # derivative numerator has degree at most 3+e, so all roots are covered.
        candidates.append(refine(z0, lo, R1))
        candidates.append(refine(hi, D(1), R0) if e else D(1))
    else:
        candidates.append(refine(z0, zp, R1))
        candidates.append(refine(zp, D(1), R0) if e else D(1))
    f = values(*sites)
    return max(dot(counts, f(x)) for x in candidates)


def complex_case(n, spare, p):
    with localcontext() as ctx:
        ctx.prec = 2 * len(str(n)) + 80
        delta = F(spare, n)
        c = 1 / (1 + p * p * delta)
        s = 1 - c
        assert c * p * delta == T(delta)
        tau = dec(p * delta)
        eta = tau / 16
        L = D(n).ln()
        assert dec(delta) * L**2 >= 1
        y = (dec(s) * L).exp()
        M = int(y)
        assert D("1e-48") < y - M < 1 - D("1e-48")
        N = n - 2 * M + p
        r = D(M) / N
        d = dstar()
        tS = 1 + d
        # Compute u independently from the stationarity condition at eta.
        w = eta**2 / ((-2 * eta).exp() + 2 * eta - 1)
        u = 1 + eta - 2 * w
        assert eta / 4 < u < eta / 2
        A = eta - w
        B = (w * (1 - w)).sqrt()
        Z2 = A * A + B * B
        Y = (Z2.ln() / 2 - d.ln()) / 2
        kappa = u / (eta * Z2)
        assert D(5) / 8 < kappa < D(512) / 675
        tests = (D(-1), -1 + r * tS, 1 - 1 / (N * eta * eta), 1 - r * eta)
        full = (N, M - p - 1, M, 1)

        def geometry():
            return (r * Y, 1 - r * A, -1 + r * d, r * B)

        def residual():
            f = values(*geometry())
            G = lambda x: dot((N, M - p - 1, M, 0), f(x))
            S0, S1, _, R1 = tests
            return (
                G(S1) - G(S0),
                G(R1) - G(D(1)) + D(M).ln() + 3 * eta.ln(),
                G(D(1)) - G(S0) - D(N).ln() - 2 * eta.ln(),
            )

        e1, e2, e3 = [x / M for x in residual()]
        dd = e1 / (1 + 1 / d)
        dB = -e2 / (B * (1 / w - 1 / Z2))
        dY = (e3 - dd / d + dB * B / Z2) / 2
        d, B, Y = d + dd, B + dB, Y + dY
        adjustment = max(map(abs, residual()))
        sites = geometry()
        vecs = [values(*sites)(x) for x in tests]
        brackets = (1 - r * (eta + u) / 2, 1 - r * u / 2)
        best = lambda row: optimize(sites, tests, row, brackets)
        norm = best(full)
        drop = norm - min(dot(full, v) for v in vecs)
        plus = [v[1] for v in vecs]
        h = [v[1] + v[2] - (2 * r).ln() for v in vecs]
        form = [(p + 1) * v[1] - v[3] for v in vecs]
        assert h[0] < h[3] - D("0.25") < h[2] < h[3] < h[1]
        slope = lambda f: (f[1] - f[0]) / (h[1] - h[0])
        interp = lambda f, z: f[0] + (z - h[0]) * slope(f)
        den = interp(form, h[3]) - form[3]
        omega = (form[2] - form[3] + (h[3] - h[2]) * slope(form)) / den
        shift = h[3] - (h[3] - h[2]) / omega
        functional = lambda f: f[2] - (1 - omega) * f[3] - omega * interp(f, shift)
        assert den > 0 and tau / 2 < omega < 3 * tau / 2 and h[0] < shift < h[1]
        unit = -functional(plus)
        assert unit > 0
        alpha0 = D(max(0, spare - 2 * M + p + 1)) / N
        lower = min(unit, alpha0 * den) - drop
        target = dec(T(delta)) * L
        correction = (3 / D(p) - dec(delta)) * eta.ln() + dec(delta) * w.ln() / 2 - eta / p
        a = int(dec(delta) * M)
        row = (spare - 2 * a, a, a, 0)
        other = tuple(x - z for x, z in zip(full, row))
        assert sum(other) == n - spare and min(row + other) >= 0 and sum(row) == spare
        topU, topV = best(row), best(other)
        actual = topU + topV - norm
        predicted = dec(delta) * kappa
        beta = (1 - dec(delta)) * kappa
        lossU = topU - max(dot(row, x) for x in vecs)
        lossV = topV - max(dot(other, x) for x in vecs)
        assert abs(drop - D(2).ln() - kappa) < D("0.01")
        assert lossU <= predicted + D("0.01")
        assert lossV <= beta - 1 - beta.ln() + D("0.01")
        assert abs(unit - target - correction) < D("0.5")
        assert lower <= actual + D("1e-30")
        assert lower >= target - 7 and actual <= target + 3
        # Deliberately unbalanced rows with huge counts. Compute E by
        # subtraction from the actual raw column logs before applying B.
        loss = D(0)
        for plus_n, minus_n in ((0, M), (M - p - 1, M - p - 1), (M - p - 1, 0), (0, 0)):
            U = (spare - plus_n - minus_n, plus_n, minus_n, 0)
            assert min(U) >= 0 and U[0] <= N
            alpha = D(U[0]) / N
            E = [dot(U, v) - alpha * dot(full, v) for v in vecs]
            loss = max(loss, abs(functional(E) + (plus_n - minus_n) * unit))
            if plus_n == minus_n:
                loss = max(loss, abs(interp(E, h[3]) - E[3] - alpha * den))
        assert loss < D("1e-55")
        print(
            f"n digits={len(str(n))} p={p:3} eta={eta:.2E} omega/tau={omega / tau:.6f}"
            f" adjustment={adjustment:.2E} drop={drop:.5f} cancellation={loss:.1E}"
            f" estimated lower/assignment offsets={lower - target:.5f}, {actual - target:.5f}"
        )


def real_case(n, spare, p):
    with localcontext() as ctx:
        ctx.prec = 2 * len(str(n)) + 70
        N, M = n - 2 * isqrt(n) - p - 1, isqrt(n)
        l = D(M).ln()
        r = D(M) / N
        d = dstar()
        B = d * (p * d.ln() - l) / (1 + d)
        Y = (B + (p + 1) * r.ln() - p * D(2).ln()) / 2
        sites = (Y / N, 1 - d * r + B / N, -1 + d * r, D(0))
        tests = (D(-1), -1 + (1 + d) * r, 1 - D(1) / N, 1 - (1 + d) * r)
        full = (N, M + p, M, 1)
        delta = F(spare, n)
        pts = [delta, 1 - delta]
        pts += [t for j in range(p + 3) if delta <= (t := F(2 * j, 2 * p + 3)) <= 1 - delta]
        pred, t = min(
            (x / 2 + abs((p + F(3, 2)) * x - round((p + F(3, 2)) * x)), x) for x in pts
        )
        t = max(dec(t), 1 / D(n).ln() ** 2)
        j = round((p + D("1.5")) * t)
        um = round(M * t - t * l / (2 * d.ln()))
        U = (round(n * t) - 2 * um - j, um + j, um, 0)
        V = tuple(x - y for x, y in zip(full, U))
        assert min(U + V) >= 0 and max(sum(U), sum(V)) <= n - spare
        best = lambda row: optimize(sites, tests, row)
        norm = best(full)
        ratio = best(U) + best(V) - norm
        drop = norm - min(dot(full, values(*sites)(x)) for x in tests)
        return abs(ratio - dec(pred) * l), drop


def run():
    data = []
    for digits in (18, 36):
        n = 15 * 10**digits
        for p in (1, 3, int(2 * D(n).ln())):
            for spare in (0, 1, n // 15, n // 2):
                data.append(real_case(n, spare, p))
    mismatch, drop = (max(z) for z in zip(*data))
    assert mismatch < 3 and drop < 6
    print("Real family", len(data), "cases")
    print(
        f"Largest absolute allocation discrepancy {mismatch:.6f}, largest test drop {drop:.6f}"
    )
    n = 60 * 10**60
    for spare, p in ((n // 6, 2), (n // 6, 3), (n // 15, 4), (n // 12, 3), (n // 12, 4)):
        complex_case(n, spare, p)
    with localcontext() as ctx:
        ctx.prec = 120
        spare = ceil(D(n) / D(n).ln() ** 2)
    p = isqrt(n // spare)
    p += int(p * (p + 1) * spare < n)
    complex_case(n, spare, p)


if __name__ == "__main__":
    run()
