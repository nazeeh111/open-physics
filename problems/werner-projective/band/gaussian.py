"""Two rational tests for removing the residual by Gaussian perturbations."""

from fractions import Fraction as F

LOW = F(69198527604950, 10**14)
MODEL = F(691985276049, 10**12)
LIMIT = F(647, 10**10)
KG = F(1445117453523, 10**12)
STEP = (F(1, 8000), F(1, 250000), F(1, 10**6))


def check(value, reason):
    if not value:
        raise ValueError(reason)


def fixed_steps():
    # At either endpoint use a >= LOW + E. Ratios of affine functions
    # with positive denominator are monotone or constant in E.
    g = F(9, 5)
    v = min((LOW + e) / (1 + g * e) for e in (0, LIMIT))
    levels = [v]
    for s in STEP:
        c = 1 / (1 + s / 2) ** 2
        d = s * c**2
        r = (1 + 2 * s) / (1 + s) ** 2 - c - d
        check(c > 0 and d > 0 and r > 0, "positive masses")
        v = min((d * (LOW + e) + e * c) / (d + e / v + g * e * r) for e in (0, LIMIT))
        levels.append(v)
    print(
        "Gaussian levels rounded down in units of 1e-15",
        [a * 10**15 // 1 for a in levels],
    )
    check(levels[-1] > MODEL and LOW * KG > 1, "visibility or reciprocal")
    return levels


def polynomial_test():
    # Write s=1/k. The common denominator for c,d,r is (2k+1)^4 (k+1)^2.
    b = 69198527604950
    e = 6470000
    unit = 10**14
    a0, a1, a2, a3 = 69198526016000, 69198527602400, 69198527604800, 69198527604900
    check(5 * (b + e) * unit > (5 * unit + 9 * e) * a0 and b > a0, "initial signs")
    for k, old, new in [(8000, a0, a1), (250000, a1, a2), (1000000, a2, a3)]:
        den = (2 * k + 1) ** 4 * (k + 1) ** 2
        c = 4 * k * k * (2 * k + 1) ** 2 * (k + 1) ** 2
        d = 16 * k**3 * (k + 1) ** 2
        r = k * (k + 2) * (2 * k + 1) ** 4 - c - d
        check(r > 0 and b > new and old > 0, "step data")
        # Unnormalized excess after charging the two corrective weights.
        z = 5 * unit * old * ((b + e - new) * d + e * c) - new * e * (
            5 * unit * den + 9 * r * old
        )
        check(z > 0, "integer dilution")
    check(b * 144511745352300 > unit**2, "reciprocal")
    check(a3 * 250 < 173 * unit and b * 250 < 173 * unit, "threshold comparison")


def run():
    # Rational sine scheme with b = 7/8, using pi < 22/7.
    b = F(7, 8)
    check(
        b + b**3 / (6 * (1 - b * b / 20)) < 1 and 2 * b * 7 / 22 > F(5, 9),
        "Gaussian sign scheme",
    )
    levels = fixed_steps()
    polynomial_test()
    check(
        all(
            v * 10**12 > bound
            for v, bound in zip(
                levels,
                [691985260160, 691985276024, 691985276048, 691985276049],
                strict=True,
            )
        ),
        "rounded assertions",
    )


if __name__ == "__main__":
    run()
