"""Exact comparisons for the marginal tests. Every displayed decimal is rational."""

from fractions import Fraction as F

kappa = F(107, 500)


def require(test, reason):
    if not test:
        raise ArithmeticError(reason)


def schur():
    # Independently multiply the series defining the comparison in (radial).
    k = kappa
    u = [F(1, 2 * i + 1) for i in range(16)]
    first = [2 + 2 * k * k, -4 * k * k, 2 * k * k]
    second = [(1 - k) ** 2, 2 * k * (1 - k), k * k]
    pol = [F()] * 19
    for i, z in enumerate(u):
        for j in range(3):
            if i:
                pol[i + j - 1] += z * first[j]
            pol[i + j] -= z * second[j]

    def a(j):
        return F(1, 2 * j + 1) if j >= 0 else F()

    def c(j):
        if j == 0:
            return F(59551, 750000)
        if j == 1:
            return -F(694061, 3750000)
        base = first[0] * a(j + 1) - (4 * k * k + (1 - k) ** 2) * a(j)
        base += (2 * k * k - 2 * k * (1 - k)) * a(j - 1) - k * k * a(j - 2)
        return base

    require(all(c(j) == pol[j] for j in range(15)), "coefficient comparison")
    require(c(2) > 0 and 2 * k * k - 2 * k * (1 - k) < 0, "positive tail")
    x = F(72, 125)
    P = sum(c(j) * x**j for j in range(11))
    d = sum(j * c(j) * x ** (j - 1) for j in range(1, 11))
    require(min(d, P - d * x) > F(1, 10000), "tangent at 72/125")
    print("Scalar curvature", d, P - x * d)


def basic():
    # Upper bounds on 1/sqrt(2), sqrt(2), and sqrt(1/80).
    q = F(".70711")
    h = F(1, 30)
    require(q**2 > F(1, 2) and F(".112") ** 2 > F(1, 80), "root bounds")
    require(6 * F(1, 75) ** 2 < h * h, "simple probability condition")
    require(1 - 2 * h * q >= F(19, 20), "minimum mass")
    r = F(".112")
    require(
        (1 - 2 * q * r) / 3 >= F(1, 4) and 8 * r <= 1 - q * r - r * r,
        "purity condition",
    )
    require(
        kappa < F(".463") ** 2 and F(1, 16) / (1 - F(".463")) < F(3, 25), "angle ratio"
    )
    require(F(1, 3) + F(".08") / (5 * F(".92")) < F(".36"), "small radii")
    print("Purity, deviation and angle thresholds verified")


def qutrit():
    h = F(1, 30)
    q = F(".70711")
    l = F(".975")
    r = F(".987")
    b = F("1.024")
    require(l > r * r and 1 - q * h - h * h >= l and 1 + q * h <= b, "variance range")
    require((1 - kappa) * F("1.15") ** 2 > b, "first cap")
    require((2 * q + q) * h < F(".095"), "diagonal and constant costs")
    require((q + h) * h <= F(".026") * r and F(".026") < F(".03") * r, "rough bound")
    require(1 + (F("2.095") + 3) / l < 9, "rough slope")
    require(F(3, 20) * r > F(".148") and F(".014") ** 2 > h * h / 6, "range")
    require(F(".537") * r > F(".530") and h * h < F(".0012"), "orthogonal component")
    d, s = F(".463"), F(".014")
    p, w = F(".530"), F(".0012")
    m, n = F(".284"), F(".017")
    require(
        d * d - p * p / 3 < F(3, 2) * m * m
        and 2 * d * s + 2 * p * w / 3 < 3 * m * n
        and s * s - w * w / 3 < F(3, 2) * n * n,
        "first linear envelope",
    )
    t = F(".38")
    require(
        kappa + t * t * b <= F(".602") ** 2 and F(".398") * r > F(".392"),
        "second support",
    )
    v = F(".392")
    f = v / (1 - t) - w
    slope = f * v / (3 * (1 - t) ** 2)
    require(slope > F(".2145") and f * f / 3 - slope > -F(".0818"), "convex envelope")
    require(
        d * d < F(".2145")
        and s * s + 2 * s * d * F("1.15") + F(".0818") < F(3, 2) * F(".26") ** 2,
        "cap",
    )
    H = F(".822")
    J = F(".655")
    require(
        kappa * (1 + F("2.095") / l) < H * H and kappa**2 * 24 < (2 * l * H * J) ** 2,
        "tangent to root",
    )
    require(h / r < F(".0338") and h * h / r < F(".00113"), "linear rounding")
    for t, v in [
        (F(".148"), F(".284") * F(".148") + F(".017")),
        (F(".87"), F(".284") * F(".87") + F(".017")),
        (F(".87"), F(".26")),
    ]:
        gap = F(".999") - H - F(".00113") / t
        require(
            gap > 0 and gap**2 > F(".0338") ** 2 / (2 * t * t) + J * J * v * v,
            "final contradiction",
        )
    print("All qutrit coefficient bounds verified")


def profile():
    for mu, e, k, m in [
        (F(19, 60), F(3, 20), F(4, 5), F(9, 4)),
        (F(1, 4), F(3, 25), F(7, 6), F(8, 3)),
    ]:
        require(k * k * mu * (1 - mu) >= (1 - 2 * mu) ** 2, "third moment")
        require(
            1 - e - k * e * m > 0
            and (1 - e - k * e * m) ** 2 > 2 * e
            and (1 - e) ** 2 > 2 * k * e * m,
            "root separation",
        )
        require(2 * (1 - 2 * mu) * m * m >= 2 - 2 * mu, "concave part of the profile")
        for x, t in [(m, e * m), (5, max(5 * e, F(".62")))]:
            a = 2 * mu * (1 + x * x) - 1
            b = 1 + (1 - 2 * mu) * (1 + x * x)
            # sqrt(a) > 1+t*sqrt(b)
            c = a - 1 - t * t * b
            require(c > 0 and c * c > 4 * t * t * b, "profile endpoint")
    require(
        F(".03") * 8 + 3 * F(".12") <= F(".62") and F(8, 16) + F(".12") == F(".62"),
        "second cut",
    )
    print("Both probability rows and all profile endpoints verified")


def finish():
    require((1 + F(1, 49)) * F(8, 7) ** 2 <= F(4, 3), "imaginary coordinate")
    require(F(3) * F(".36") == F("1.08") and 3 * F("1.08") == F("1.8") ** 2, "residual")
    require(F(5, 2) * (F(".6") / 64) ** 2 < F(".015") ** 2, "off-diagonal row")
    require((F(".182") - 4 * F(".015")) ** 2 > 3 * F("1.25") / 16**2, "second readout")
    require(
        F(".182") ** 2 / 3 + (F(".182") + 2 * F(".015")) ** 2 + 2 * F(".015") ** 2
        < F(".24") ** 2,
        "spectrum",
    )
    require(
        F(1, 3) - F(".24") > F(".09")
        and 3 * F(".09") ** 2 > (F(".06") * F("2.5")) ** 2,
        "Jordan factor",
    )
    require(
        (F("1.35") / F(".6") - 1) ** 2 > F(6, 4)
        and F(".06") * 64 - F("1.35") > F("1.8"),
        "closing contradiction",
    )
    print("Imaginary, spectral and closing constants verified")


if __name__ == "__main__":
    schur()
    basic()
    qutrit()
    profile()
    finish()
