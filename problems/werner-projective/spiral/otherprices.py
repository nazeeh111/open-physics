"""Alternative spherical comparison using triple products, rational budgets, and cyclic words."""

from math import factorial as fac
from fractions import Fraction as R
import json
from pathlib import Path
from cyclic import summary


def gaunt(a, b, c):
    n = a + b + c
    if n % 2 or n < 2 * max(a, b, c):
        return R()
    s = n // 2
    z = R(fac(s) ** 2, fac(n + 1))
    for d in [s - a, s - b, s - c]:
        z *= R(fac(2 * d), fac(d) ** 2)
    return z


def coefficient(v, l):
    raw = R()
    for i, x in enumerate(v):
        for j in range(max(0, i - l), min(len(v), i + l + 1)):
            if x * v[j]:
                raw += x * v[j] * gaunt(i, j, l)
    return raw


def prices(exe, standalone=False):
    data = json.loads(Path(__file__).with_name("polygons.json").read_text())
    b = [0] * 513
    for j, x in enumerate(data["axes"]):
        b[2 * j] = x * (4 * j + 1)
    mu = (1 + 2 * coefficient(b, 2) / coefficient(b, 0)) / 3
    beta = R(449, 500) + R(51, 500) * mu * R(10**16, 9994182859735758) ** 2
    ref = [R(1)]
    for a, d in [
        (-677120330488512, 1000018193159),
        (483849243727984, 1000045076801),
        (-249662042304690, 1000083421887),
        (85138888812188, 1000132929009),
        (-7551814167267, 1000193296174),
        (-9832431134753, 1000264218596),
        (4823648804361, 1000345388508),
        (-1709154049270, 1000436494971),
        (2285278736, 1000537223693),
        (-1344034909000, 1000647256837),
    ]:
        ref.append(R(a * d, 1000003068136 * 10**15) / beta)
    ref = {2 * i + 1: x for i, x in enumerate(ref)}
    # Round up the three addition-theorem bounds separately.
    k = {
        1: R(1),
        3: R("-.6795963"),
        5: R(".4889024"),
        7: R("-.2512732"),
        9: R(".0828163"),
        11: R("-.0066385"),
        13: R("-.0094595"),
        15: R(".0047987"),
        17: R("-.0017282"),
        21: R("-.0013519"),
        25: R("-.0001155"),
    }
    f, g, h = R("3.154"), R("9.728"), R("111.364")
    assert sum((2 * j + 1) * x * x for j, x in k.items()) < f * f
    assert sum(j * (j + 1) * (2 * j + 1) * x * x for j, x in k.items()) < 2 * g * g
    assert (
        sum((j * j + j + 11) ** 2 * (2 * j + 1) * x * x for j, x in k.items()) < h * h
    )
    w = R("7.788")
    r = R("0.715")
    mult = R("0.71542") * (r + R("0.00181") * w)
    const = R("0.71542") * h * h * (R("0.00042") + R("0.00181") / w)
    q = data["filter"]
    den = coefficient(q, 0)
    Z = {1: {}, -1: {}}
    z = []
    terms = []
    for j, x in k.items():
        a = coefficient(q, j) / den
        shrink = 1 - R(11, 49152) * r * a
        assert 0 <= shrink <= 1
        cost = mult * x * x * (j * (j + 1) + 11) ** 2 / 24
        for sgn in Z:
            Z[sgn][j] = sgn * x * shrink**2 + cost / 24576
        terms.append(cost)
        z.append(cost / abs(x) / 24576)
    assert max(z) < R("0.000998")
    v = R("1.0003") * R("0.000998")
    u = 1 + v
    x = R("0.009") * g + 11 * (R("0.00390") + R("0.00042") * f) + R("0.458")
    charge = 2 * (x * u + const * u * u / 24 + 6) + max(terms) * (2 + v) * v
    if not standalone:
        summary(exe, ref, Z, charge / 49152)
    return Z, charge / 49152


if __name__ == "__main__":
    prices(Path.cwd() / "cycles")
