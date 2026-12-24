"""Second check of the finite integer witness, using Legendre quotients and moments."""

import json
from fractions import Fraction
from math import factorial
from pathlib import Path

P = 2**192
S = 2**128
T = 2**80
D = 2048


def insist(ok, why):
    if not ok:
        raise ArithmeticError(why)


def poles(rows):
    # The quotient P_j/P_{j-1} is increasing between poles.
    H = 2**244
    last = P
    insist(len(rows) == 1024, "count")
    for z, a, b, w in rows:
        insist(
            1 < z and z + 1 < last and min(a, b, w) > 0 and max(a, b, w) <= S,
            "root chart",
        )
        last = z - 1
        x = (z - 1) * (H // P)
        y = (z + 1) * (H // P)
        # lower envelope, upper left endpoint, lower right endpoint, upper envelope
        l, u, v, h = x, x, y, y
        small = large = H
        for j in range(2, D + 1):
            insist(l <= u <= v <= h and l * h > 0, "intermediate pole")
            small = small * min(abs(l), abs(h)) // H
            large = -((-large * max(abs(l), abs(h))) // H)
            c = (j - 1) * H * H
            f = (2 * j - 1) * x
            g = (2 * j - 1) * y
            l = (f + (-c) // l) // j
            u = -((-f + c // u) // j)
            v = (g + (-c) // v) // j
            h = -((-g + c // h) // j)
        insist(u < 0 < v and small > 0, "crossing")
        insist((a - 1) * H <= S * x and (a + 1) * H >= S * y, "z difference")
        for r, m, s in ((b - 1, w - 1, -1), (b + 1, w + 1, 1)):
            limit = H * H - (x if s > 0 else y) ** 2
            insist(s * (r * r * H * H - S * S * limit) >= 0, "radius difference")
            p = small if s > 0 else large
            insist(s * (m * D**3 * p * p - S * limit) >= 0, "weight difference")


def arctan(k):
    y = Fraction(0)
    for j in range(48):
        y += Fraction((-1) ** j, (2 * j + 1) * k ** (2 * j + 1))
    return y


def longitudes(cos):
    H = 2**170
    f = 16 * arctan(5) - 4 * arctan(239)
    insist(20 * H < 5**97, "pi series error")
    p = (H * f) // 1
    insist(len(cos) == D // 2 + 1 and max(map(abs, cos)) <= S, "azimuth range")
    for j, k in enumerate(cos):
        x = p * j // D
        insist(0 <= x < 2 * H, "Taylor interval")
        u = a = H
        for t in range(1, 46):
            u = u * x * x // ((2 * t) * (2 * t - 1) * H * H)
            a += (-1) ** t * u
        insist(
            2**92 * H < factorial(92) and abs(k * H - S * a) + 200 * S <= H,
            "cosine series",
        )


def independent_coefficients():
    # Express each P_l in monomials via its generating function recurrence.
    p = [[Fraction(1)], [Fraction(0), Fraction(1)]]
    for j in range(1, 11):
        q = [Fraction(0)] + [(2 * j + 1) * v / (j + 1) for v in p[-1]]
        for i, v in enumerate(p[-2]):
            q[i] -= j * v / (j + 1)
        p.append(q)
    # Odd moments by products of t^j times the taper and t^(j+1) times the taper.
    g = [Fraction(D - i) for i in range(D)]
    norm = sum((2 * i + 1) * x * x for i, x in enumerate(g))
    moments = {}
    for j in range(6):
        v = [Fraction(0)] * (len(g) + 1)
        for k, x in enumerate(g):
            v[k + 1] += (k + 1) * x / (2 * k + 3)
            if k:
                v[k - 1] += k * x / (2 * k - 1)
        moments[2 * j + 1] = sum((2 * i + 1) * x * v[i] for i, x in enumerate(g)) / norm
        g = v
    lamps = (100000000, -67987023, 49052272, -25632610, 9223060, -1777802)
    coeff = [Fraction(0) for i in range(6)]
    for j, lamp in enumerate(lamps):
        l = 2 * j + 1
        ratio = sum(moments[k] * p[l][k] for k in range(1, l + 1, 2))
        insist(abs(ratio) <= 1, "filter multiplier")
        for k in range(j + 1):
            coeff[k] += (
                p[l][2 * k + 1] * Fraction(lamp * (2 * l + 1), 10**8) * ratio * ratio
            )
    return coeff, moments[1]


def direct(data, x, y):
    j, k = divmod(x, 2 * D)
    h, l = divmod(y, 2 * D)
    _, z, r, a = data["latitude"][j]
    _, t, u, b = data["latitude"][h]
    i = (k - l) % (2 * D)
    if i > D:
        i = 2 * D - i
    lon = data["azimuth"][i] if i <= D // 2 else -data["azimuth"][D - i]
    v = Fraction(z * t, S * S) + Fraction(r * u * lon, S * S * S)
    p = 0
    for q in reversed(data["kernel"]):
        p = p * v * v + Fraction(q, S)
    return (T * p * v * a * b) // (S * S)


def check(data):
    insist(set(data) == {"latitude", "azimuth", "kernel"}, "keys")
    poles(data["latitude"])
    longitudes(data["azimuth"])
    coeff, s = independent_coefficients()
    insist(s == Fraction(4196350, 4196353), "first moment")
    insist(
        len(data["kernel"]) == 6 and sum(abs(q) for q in coeff) * (11 * 2**11) < 2**32,
        "growth",
    )
    for x, y in zip(data["kernel"], coeff, strict=True):
        insist(abs(x - y * S) <= 1, "coefficient error")
    insist(2**12 + 7 * 2**32 < S // T, "matrix truncation")
    c = 691999 * T // 1000000 + 2**45
    q = s * s * T - 2**45
    insist(q * 173 > 250 * c, "strict comparison")
    return q, c


if __name__ == "__main__":
    values = json.loads(Path(__file__).with_name("matrix.json").read_text())
    q, c = check(values)
    print("second finite calculation", q, c, 173 * q - 250 * c)
