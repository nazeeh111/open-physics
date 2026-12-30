"""Exact local diagnostics for the erased adaptive experiment.

Python 3.11+, standard library. The test points have u=1/2 and
rational tail splits. They are not the exact equal-Z path.
No numerical estimate of the asymptotic cutoff relies on these checks.
"""

from fractions import Fraction as F


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def ell(q, a, b, t):
    return t ** (2 * (q - a - b) + 1) * (1 - t) ** (2 * a) * (1 + t) ** (2 * b)


def slope(q, a, b, t):
    return ell(q, a, b, t) * ((2 * (q - a - b) + 1) / t - 2 * a / (1 - t) + 2 * b / (1 + t))


def test(q):
    y = F(1, 2 * q)
    x = 1 - y
    droot = (1 - F(2, q)) ** ((q - 2) // 2) * F(2, q)
    d = droot**2
    R = (1 - x * x) / (x * x * droot)
    count = 0
    contraction = derivative = F(0)
    for a in range(q + 1):
        for b in range(q - a + 1):
            if (a, b) in ((0, 0), (1, 1)):
                continue
            m = q - a - b
            # Each is an exact lower bound on the continuous row norm squared.
            t = F(b - a, q)
            M = max(
                4 ** abs(a - b) * d ** min(a, b),
                F(m, q) ** m * F(q - m, q) ** (q - m),
                t ** (2 * m) * (1 - t) ** (2 * a) * (1 + t) ** (2 * b),
            )
            norm = M * x ** (2 * q + 1) * R ** (a + b)
            top = ell(q, a, b, x) / norm
            for v in (F(1, q * q), F(1, 4)):
                w = y * v
                U = (ell(q, a, b, w) + ell(q, a, b, y - w)) / norm
                Up = y * (slope(q, a, b, w) - slope(q, a, b, y - w)) / norm
                # Replacing M by a lower bound increases both quantities.
                contraction = max(contraction, top + U)
                derivative = max(derivative, q * q * R**q * Up**2 / (4 * U))
                count += 1
    require(contraction < F(19, 20), (q, "contraction"))
    require(derivative < 100, (q, "derivative"))
    # Only the print formatter rounds the two upper diagnostics.
    print(
        "degree",
        q,
        "rows and splits",
        count,
        "max g upper",
        f"{float(contraction):.6f}",
        "max scaled derivative square upper",
        f"{float(derivative):.6f}",
    )


def probe(q, m, parts):
    # The exact identity is evaluated with the actual x in place of x_*.
    y = F(1, 2 * q)
    x = 1 - y
    droot = (1 - F(2, q)) ** ((q - 2) // 2) * F(2, q)
    d = droot**2
    R = (1 - x * x) / (x * x * droot)
    a, b = (q - m + 1) // 2, (q - m) // 2
    j = a - b
    require(j in (0, 1) and a - 1 - j >= 0, "count")
    require(a == b + j and m + (q - 1) * j + q * (a - 1 - j) == a * (q - 2), "totals")
    for u, v in ((a, b), (0, 1), (0, 0), (1, 1)):
        require(max(abs(u - F(1, 2)), abs(v - F(1, 2)), abs(1 - u - v)) <= q - 2, "radius")
    require(sum(parts) == 1, "spectrum")
    spectrum = [x] + [y * t for t in parts]

    def marginal(i, h):
        return sum(ell(q, i, h, t) for t in spectrum)

    def H(i, h):
        return marginal(i, h) / ell(q, i, h, x)

    # The unknown M_ab cancels from the normalized ratio.
    s_ratio_times_M = (
        marginal(a, b)
        * (marginal(0, 1) / 4) ** j
        * marginal(0, 0) ** (a - 1 - j)
        / (marginal(1, 1) / d) ** a
    )
    b_times_M = (
        y ** (2 * m + 1)
        / (x ** (2 * q + 1) * R ** (q - m))
        * ((1 + x) ** 2 / (4 * x * x * R)) ** j
    )
    exact = s_ratio_times_M / b_times_M
    J = sum(
        t ** (2 * m + 1) * (1 - y * y * t * t) ** (2 * b) * (1 - y * t) ** (2 * j)
        for t in parts
    )
    factor = H(0, 1) ** j * H(0, 0) ** (a - 1 - j) / H(1, 1) ** a
    require(exact == (ell(q, a, b, x) / y ** (2 * m + 1) + J) * factor, "probe identity")
    require(abs(exact - J) <= F(1, q**5), "small additive substitution error")
    # Uniform lower bound on J'(t), t in [1/2,1].
    lower = F(1, 2) ** (2 * m + 1) * (1 - y * y) ** (2 * b) * (1 - y) ** (2 * j)
    lower *= (2 * m + 1) - 4 * b * y * y / (1 - y * y) - 2 * j * y / (1 - y)
    require(lower >= F(1, 2 ** (2 * m + 3)), "inversion")


if __name__ == "__main__":
    for q in (12, 24, 48):
        test(q)
    count = 0
    for q in (32, 48):
        for m in (1, 2, 3, 4):
            for parts in (
                [F(1)],
                [1 - F(1, q), F(1, q)],
                [1 - F(2, q), F(1, 2 * q), F(3, 2 * q)],
            ):
                probe(q, m, parts)
                count += 1
    print(count, "exact probe ratios, count/radius checks and derivative enclosures")
