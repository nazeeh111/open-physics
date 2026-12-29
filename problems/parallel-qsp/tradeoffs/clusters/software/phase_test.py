"""Checks for large.tex. Run python3 -B software/phase_test.py. No dependencies.

The branch checks, derivative jumps, rational example and transition
certificate use exact arithmetic. Numerical phase checks use Decimal
with 68 digits. They check the finite model, not the polynomial norm.
"""

from decimal import Decimal as D
from decimal import getcontext
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

getcontext().prec = 68
Z, O, H = D(0), D(1), D(".5")
Q = F(1, 2)
quarter = F(1, 4)


def dec(x):
    return D(x.numerator) / x.denominator if isinstance(x, F) else D(x)


def c(x, p):
    return 2 * x * (x + p) * (1 - x - p)


def j(y, p):
    return (1 + 0 * y) / 2 - 2 * y * y - p + (4 * p - 1) * p * y / (p + y)


def cp(x, p):
    return 2 * (p * (1 - p) + 2 * (1 - 2 * p) * x - 3 * x * x)


def jp(y, p):
    return -4 * y + (4 * p - 1) * p * p / (p + y) ** 2


def continuous(x, p):
    # Return the model value per slot and an attaining real overlap fraction.
    y = Q - x
    if p + x >= 1:
        return F(0), F(0)
    if p <= quarter:
        q1 = 2 * x - 3 * x * x - 3 * x * p
        q2 = 2 * x - 3 * x * x - (1 - x) * p
        q3 = 3 * Q * x - 2 * x * x - p + 2 * x * p
        return max(q1, q2, q3), x
    if p <= y:
        return 2 * x - 3 * x * x - 3 * x * p, x
    if p <= x:
        return j(y, p), 2 * p * y / (p + y)
    return c(x, p), 2 * x * (1 - x - p)


def branches(k, r, p):
    # Direct evaluation of transfer.tex (tr:branches), common denominator T.
    den, num = p.denominator, p.numerator
    T = 2 * k * den
    a, b = 2 * r * den, 2 * (k - r) * den
    d = min(b, 2 * k * num)
    A, B = min(a, d), min(k * den - a, d)
    u, v, z = (k - r) * A - r * d, A + B, a + 2 * B - d

    def value(e):
        return (
            (r - e) * (b - d)
            + (k - r - e) * (a - A)
            + e * (b - B)
            + max(0, (k - r) * A - r * d - e * (A + B))
        )

    vals = [value(e) for e in range(r + 1)]
    sel = r if v <= z else min(r, (u + z) // v)
    assert vals[sel] == min(vals)
    assert all(x == 2 * r * (b - d) + max(-e * z, e * (v - z) - u) for e, x in enumerate(vals))
    x = F(r, k)
    rel, h = continuous(x, p)
    assert 0 <= h <= x and value(k * h) == k * T * rel
    if v:
        bend = max(F(0), min(F(r), F(u, v)))
        assert value(bend) >= k * T * rel
    assert min(vals[0], vals[-1]) >= k * T * rel
    gap = F(vals[sel], T) - k * rel
    assert 0 <= gap <= F(1, 8)
    if p <= quarter:
        assert gap == 0 and sel == r
    if p >= quarter and p + x < 1 and p >= Q - x:
        f = (k * h) % 1
        assert gap == min(z * f, (v - z) * (1 - f)) / T
    if quarter <= p <= Q:
        assert rel == max(2 * x - 3 * x * x - 3 * x * p, c(x, p), j(Q - x, p))
    return F(vals[sel], T)


def maxima(p):
    xc = (1 - 2 * p + (1 - p + p * p).sqrt()) / 3
    xc = min(xc, p)
    y = O / 10
    for _ in range(13):
        y -= (4 * y * (p + y) ** 2 - (4 * p - 1) * p * p) / (4 * (p + y) * (p + 3 * y))
    assert abs(jp(y, p)) < D("1e-58")
    y = min(y, H - p)
    return xc, y


@lru_cache(None)
def winf(rho):
    p = dec(rho)
    if p <= O / 4:
        return max((2 + p) ** 2 / 12 - p, 9 * O / 32 - p / 4 + p * p / 2)
    if p >= 1:
        return Z
    xc, y = maxima(p)
    return max(c(xc, p), j(y, p)) if p <= H else c(xc, p)


def exact_suite():
    tests = 0
    widest = F(0)
    budgets = {F(i, d) for d in range(1, 19) for i in range(d + 1)}
    budgets.update([F(1, 10), F(3, 8), F(5, 8), F(389, 1000), F(39, 100), F(11, 10)])
    for k in range(2, 39):
        for p in sorted(budgets | {F(i, 2 * k) for i in range(2 * k + 1)}):
            vals = [branches(k, r, p) for r in range(1, k // 2 + 1)]
            tests += len(vals)
            kW = max(vals)
            delta = dec(kW) - k * winf(p)
            assert -3 * O / (4 * k) - D("1e-60") <= delta <= O / 8 + D("1e-60")
            if p <= quarter:
                assert delta <= D("1e-60")
            if p == F(1, 10) and k == 30:
                assert k * (k * F(107, 400) - kW) == F(3, 4)
            widest = max(widest, F(round(delta * 10**12), 10**12))
    for n in range(251, 500):
        p = F(n, 1000)
        assert cp(Q - p, p) - (2 - 6 * (Q - p) - 3 * p) == 3 * Q - 3 * p
        assert -jp(Q - p, p) - cp(p, p) == (1 - 2 * p) * (2 - 6 * p + 8 * p * p)
        assert -cp(1 - p, p) == 2 * (1 - p)
    print("exact branch triples", tests, "largest observed k(Wk-Winf)", float(widest))
    print("derivative jumps passed, sharp lower loss 3/4 attained at k=30, rho=1/10")


def period24():
    for k in range(2, 721):
        # Direct branch minimum at rho=5/8 using the integer numerator.
        # In this regime A=x, B=y, so only two neighboring integers can win.
        best = 0
        for r in range(1, k // 2 + 1):
            z = max(0, 3 * k - 8 * r)
            lo = r * z // (4 * k)

            def val(e, r=r, z=z, k=k):
                return max((2 * r - e) * z, r * z + e * (4 * k - z))

            best = max(best, min(val(lo), val(lo + 1)))
        kW = F(best, 8 * k)
        if k < 36:
            assert kW == max(branches(k, r, F(5, 8)) for r in range(1, k // 2 + 1))
        rem = k % 24
        phase = max(F(1, 9) - F(rem, 864), F(7, 72) + F(rem, 1728))
        err = kW - F(25 * k, 432) - phase
        assert abs(k * err) < 110
        if k % 72 == 24:
            assert err == 0
    print("period-24 formula and 10 exact equality widths through k=720 passed")


def tie():
    # Stationary values cross strictly between 3/8 and 39/100.
    p = F(39, 100)
    assert jp(Q - p, p) < 0 and jp(F(1, 10), p) < 0
    assert c(F(9, 25), p) > j(F(9, 100), p) + jp(F(9, 100), p) ** 2 / 8
    lo, hi = D(".375"), D(".39")
    for _ in range(178):
        p = (lo + hi) / 2
        x, y = maxima(p)
        if c(x, p) < j(y, p):
            lo = p
        else:
            hi = p
    rho = (lo + hi) / 2
    x, y = maxima(rho)
    z = 1 - rho - x
    assert abs(c(x, rho) - j(y, rho)) < D("1e-53")
    assert abs(rho - (1 - z) * (1 - 3 * z) / (1 - 2 * z)) < D("1e-62")
    e = c(x, rho) - H + 2 * rho - 4 * rho**2
    assert abs(6 * y * y + 4 * rho * y + e) < D("1e-52")
    assert abs((4 * rho * rho - 6 * e) * y - rho * (8 * e + 9 * (4 * rho - 1) * rho)) < D(
        "1e-52"
    )
    M = z * (1 - 2 * z)
    assert M > D(".12455") and (rho + y) / 4 < D(".1225")
    print("unique large-budget crossing", rho)
    print("cubic x*", x, "J x*", H - y)
    print("M at tie", M)
    return rho, x, y


class Pair:
    """a+b sqrt(2) mod 5. Used only for the elementary degree check."""

    def __init__(self, a, b=0):
        self.a, self.b = a % 5, b % 5

    def __add__(x, y):
        y = y if isinstance(y, Pair) else Pair(y)
        return Pair(x.a + y.a, x.b + y.b)

    __radd__ = __add__

    def __neg__(x):
        return Pair(-x.a, -x.b)

    def __sub__(x, y):
        return x + (-y)

    def __rsub__(x, y):
        return (-x) + y

    def __mul__(x, y):
        y = y if isinstance(y, Pair) else Pair(y)
        return Pair(x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a)

    __rmul__ = __mul__

    def norm(x):
        return (x.a * x.a - 2 * x.b * x.b) % 5


def certificate():
    def poly(z):
        d = 1 - 2 * z
        r = (1 - z) * (1 - 3 * z)
        g = 2 * z * z * (1 - z) * (1 - z)
        h = 2 * g * d - d * d + 4 * d * r - 8 * r * r
        b = 4 * r * r - 3 * h
        a = 4 * h + 36 * r * r - 9 * r * d
        return 12 * r * r * a * a + 8 * r * r * a * b + h * b * b

    tab = [[poly(Pair(a, b)).norm() for b in range(3)] for a in range(5)]
    assert tab == [[4, 4, 4], [1, 3, 3], [4, 1, 4], [1, 2, 3], [4, 2, 4]]
    assert all(poly(Pair(a, b)).norm() for a in range(5) for b in range(5))
    print("norm table for the degree certificate", tab)


def phi(x, p, mode):
    z = 1 - x - p
    if mode == "C":
        return 2 * x * z, 2 * (z - x), z, H
    y = H - x
    return 2 * p * y / (p + y), -2 * (p / (p + y)) ** 2, z, p + y


def psi(t, z, v):
    f = t % O
    if f < 0:
        f += 1
    return min(z * f, (v - z) * (1 - f))


def principal(k, r, p):
    # Direct line formula, independent of h'(x), gamma and the phase limit.
    x = D(r) / k
    b = 1 - x
    d = min(p, b)
    A, B = min(x, d), min(H - x, d)
    u = (k - r) * A - r * d
    j0 = min(r, int(u / (A + B)))

    def value(e):
        return (
            (r - e) * (b - d) + (k - r - e) * (x - A) + e * (b - B) + max(Z, u - e * (A + B))
        )

    return min(value(j0), value(min(r, j0 + 1)))


def phase_checks(tied):
    rho, x, y = tied
    t = 2 / D(5).sqrt()
    irr = t**3 / (4 * (t + t**3 - 1))
    y1 = irr * (1 - t) / t
    slopes = [
        ("irrational lambda", H, 1 / (2 * D(3).sqrt()), "C"),
        ("rational lambda", irr, H - y1, "J"),
        ("tied", rho, x, "C"),
    ]
    for name, p, xx, mode in slopes:
        h, lam, z, v = phi(xx, p, mode)
        gamma = h - lam * xx
        M = z * (v - z) / v
        if mode == "J":
            assert abs(lam + 8 * O / 5) < D("1e-64")
            assert abs(
                gamma - t * t * (1 + t * t) * (3 * t - 2) / (2 * ((1 + t * t) * t - 1))
            ) < D("1e-63")
            assert abs(jp(y1, p)) < D("1e-64")
        if p == H:
            assert abs(gamma - O / 6) < D("1e-64")
        print(name, "M", M)
        W = winf(p)
        for k in [50, 200, 1000, 4000, 10**5, 10**7]:
            if k <= 4000:
                rs = range(1, k // 2 + 1)
            else:
                # Both stationary losses dominate squared distance,
                # and every integer premium is at most 1/8.
                centers = [xx] + ([H - y] if name == "tied" else [])
                radius = isqrt(k) + 3
                rs = [
                    i
                    for ctr in centers
                    for i in range(int(k * ctr) - radius, int(k * ctr) + radius + 1)
                    if 1 <= i <= k // 2
                ]
            delta = max(principal(k, i, p) for i in rs) - k * W
            if mode == "J":
                target = max(psi(k * gamma + D(a) / 5, z, v) for a in range(5))
                assert abs(delta - target) < 50 * O / k
                assert 4 * M / 5 <= target <= M
            else:
                target = M
            assert delta <= target + O / (4 * k) + D("1e-40")
            print(f"k={k:8d} observed={delta:.10f} leading={target:.10f}")


if not __debug__:
    raise RuntimeError("Run the independent checks without -O.")


if __name__ == "__main__":
    exact_suite()
    period24()
    certificate()
    phase_checks(tie())
