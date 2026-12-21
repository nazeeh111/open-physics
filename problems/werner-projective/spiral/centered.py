"""Alternative centered Fourier computation using exact rational input generation."""

from math import isqrt, factorial
from fractions import Fraction as Fr
from pathlib import Path
import sys

n = 49152
p = 2**60
b = 2**142
v = 257201160821665
u = 100000000000000


def mul(x, y):
    a, c = x
    d, e = y
    return (a * d - c * e) // b, (a * e + c * d) // b


def down(z):
    return [r * p // b for r in z]


def advance(t, k):
    w = (b, 0)
    while k:
        if k % 2:
            w = mul(w, t)
        t = mul(t, t)
        k >>= 1
    return w


def arrays():
    def atan(j):
        return sum(Fr((-1) ** q, (2 * q + 1) * j ** (2 * q + 1)) for q in range(45))

    a = (16 * atan(5) - 4 * atan(239)) / 8192
    cr = int(b * sum((-1) ** k * a ** (2 * k) / factorial(2 * k) for k in range(10)))
    si = int(
        b * sum((-1) ** k * a ** (2 * k + 1) / factorial(2 * k + 1) for k in range(10))
    )
    z = b, 0
    for j in range(8192):
        yield down(z)
        z = mul(z, (cr, si))
    den = u * u + v * v
    y = isqrt(u * u * b * b // den), isqrt(v * v * b * b // den)
    z = advance(y, n - 1)
    z = -z[1], z[0]
    t = (u * u - v * v) * b // den, -(2 * u * v * b // den)
    for j in range(n):
        yield down(z)
        z = mul(z, t)


def height(r):
    num = r.numerator
    den = r.denominator
    return Fr(n * num * num, den * den + num * num)


def floorroot(a, d):
    return isqrt(a * p * p // d)


def point(r):
    h = height(r)
    i = (2 * h.numerator + h.denominator) // (2 * h.denominator)
    a = r.numerator**2
    d = r.denominator**2
    l = floorroot(d * (2 * i - 1), a * (2 * (n - i) + 1)) if i else 0
    t = floorroot(a * (2 * n - 2 * i - 1), d * (2 * i + 1)) if i < n else 0
    return i, l, t


def radii(i, m, w):
    r = Fr(i, m)
    g = (w * 2 * r - 1 - r * r) / (w * 2 * r + 1 + r * r)
    return r, max(Fr(1, 2), g)


def inputs(m, k, w):
    print(k, m)
    for d in arrays():
        print(*d)
    for i in range(1, n):
        print(
            floorroot((2 * i - 1) * (2 * (n - i) - 1), (2 * i + 1) * (2 * (n - i) + 1))
        )
    for i in range(1, m + 1):
        r, g = radii(i, m, w)
        print(*point(r * g), *point(r / g), int(g * p))


def amend(r):
    h = height(r)
    i = point(r)[0]
    v = lambda j: Fr(349, 1000) if not j else Fr(1, 24 * j)
    ans = v(i) + v(n - i)
    if i == 0:
        return ans - h
    # KL bound via integration
    return ans - (h - i) ** 2 / (2 * max(i, h))


m, k, w = 1680, 7970, 1280


def test(file):
    mx = Fr(w - 1, w + 1)
    tail = 4 * (1 + Fr(n, k + 1)) * mx ** (k + 1) / ((k + 1) * (1 - mx))
    assert tail < Fr(1, 10**5)
    H = 16384
    growth = 2 + Fr(10 * H, p)
    bound = (5 * H // 4 + 2) * (growth**14 - 1) / (growth - 1)
    assert bound * 65536 * 50000 < p
    assert Fr(11 * n * k * 65536, p) + Fr(1, 50000) + Fr(1, 10**5) < Fr(4, 10**4)
    vals = [Fr(0)] * 4
    for i, s in zip(range(1, m + 1), Path(file).read_text().splitlines(), strict=True):
        r, g = radii(i, m, w)
        assert g <= mx
        V, B, L = map(int, s.split())
        assert 0 <= V <= L + 65536 and L <= p // 4 and B >= 0
        q = Fr(V * 65536, p) + Fr(5 * B * 65536, 16384**2 * p)
        f = (amend(r * g) + amend(r / g)) / 2 + Fr(n, 2) * (
            (1 - g * g) * r / (g * (1 + r * r))
        ) ** 2
        h = Fr(n, 2 * m * m) * Fr(i * i, (i - 1) ** 2) if i > 1 else Fr(2 * n, m * m)
        # Both neighboring intervals use this endpoint. Take the larger error
        # and the smaller of the two allowances.
        j = sum(min(i + 1, m) * 1000 > m * t for t in [16, 22, 90])
        value = q + f + h + Fr(4, 10000)
        assert value < Fr([890, 765, 735, 715][j], 1000), (j, i, value)
        vals[j] = max(vals[j], value)
    mass = flux = Fr(0)
    for s, change in [(90, 20), (22, 30), (16, 125)]:
        mass += Fr(change * 2 * s * s, 1000 * (1000000 + s * s))
        flux += Fr(change * 2 * s, 1000000 + s * s)
    assert mass <= Fr(42, 100000) and flux <= Fr(9, 1000)
    for x, bound in zip(vals, [87123, 74951, 72249, 70712], strict=True):
        assert x * 100000 < bound
    print("Real strip upper bounds", *[round(float(z), 9) for z in vals])


if __name__ == "__main__":
    if len(sys.argv) == 1:
        inputs(m, k, w)
    else:
        test(sys.argv[1])
