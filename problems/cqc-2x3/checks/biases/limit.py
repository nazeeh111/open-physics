"""Rational obstruction for the separate paired estimates, Section 7.
The two laws below are incompatible with measurements of a single state.
"""

from math import isqrt
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled.")

laws = [
    (Q(84569, 145000), Q(64, 100), Q(6, 100)),
    (Q(29273, 72500), Q(9, 100), Q(96, 100)),
    (Q(13, 1000), Q(0), Q(-1)),
]
m = Q(593933, 1450000)
assert sum(w for w, u, v in laws) == 1
assert all(w > 0 and u * u + v * v <= 1 for w, u, v in laws)
assert sum(w * u for w, u, v in laws) == sum(w * v for w, u, v in laws) == m


def g(s, n=240):
    """Bounds on g(sqrt(s)) for 0 <= s < 1."""
    assert 0 <= s < 1
    f = sum(s**j / (2 * j * (2 * j - 1)) for j in range(1, n))
    return f, f + s**n / (2 * n * (2 * n - 1) * (1 - s))


def disk(u, v):
    if not u * v:
        return Q(0), Q(0)
    a, b = g(u * u + v * v)
    c, d = g(u * u)
    e, f = g(v * v)
    return a - d - f, b - c - e


raw = sum(w * disk(u, v)[1] for w, u, v in laws) - disk(m, m)[0]
assert raw < -Q(398, 100000)
A = sum(w * (u - m) ** 2 for w, u, v in laws)
B = sum(w * (u - m) * (v - m) for w, u, v in laws)
C = sum(w * (v - m) ** 2 for w, u, v in laws)
# The direction (71,48/sqrt(8))/73 bounds the square root from below.
assert 71**2 + 48**2 // 8 == 73**2
k = C + 2 * Q(151, 100000)
a = k * Q(217, 219) - A
b = k * Q(194, 219) + 2 * B
c = k * Q(217, 219) - C
assert a > 0 and 4 * a * c > b * b


def hinge(t, x):
    return max(0, x - t)


def upper(t):
    # Supremum over the ellipse, less the matched call value.
    x = sum(w * hinge(t, u) for w, u, v in laws) - hinge(t, m)
    y = sum(w * hinge(t, v) for w, u, v in laws) - hinge(t, m)
    assert x >= 0 and y >= 0
    if 3 * x <= y:
        return Q(0)
    if 3 * y <= x:
        return x - y
    s = (9 * x * x + 9 * y * y - 6 * x * y) / 8
    unit = 10**15
    z = Q(1 + isqrt((s.numerator * unit**2) // s.denominator), unit)
    assert z * z >= s
    return z - y


def proof(n):
    cut = [Q(0), laws[0][2], laws[1][1], m, laws[0][1]]
    assert cut == sorted(cut)
    f = h = Q(0)
    scale = 10**18
    for l, r in zip(cut, cut[1:]):
        step = (r - l) / n
        t = l
        v = upper(t)
        z = t * t / (1 - t * t)
        for _ in range(n):
            u, y = v, z
            t += step
            v = upper(t)
            z = t * t / (1 - t * t)
            # Integrate a chord, and the product of two nonnegative chords.
            f += step * (u + v) / 2
            term = step * ((2 * u + v) * y + (u + 2 * v) * z) / 6
            h += Q(-(-term * scale // 1), scale)
        assert t == r
    return f, h


def main():
    f, h = proof(128)
    print(
        "Upper bounds in units of 10^-9 nats",
        -(-raw * 10**9 // 1),
        -(-f * 10**9 // 1),
        -(-h * 10**9 // 1),
    )
    assert f < Q(151, 100000) and h < Q(246, 10**6)
    # Log 2 is twice atanh(1/3).
    log2 = 2 * (
        sum(Q(1, (2 * i + 1) * 3 ** (2 * i + 1)) for i in range(15))
        + Q(9, 8 * 31 * 3**31)
    )
    assert log2 < Q(694, 1000)
    assert -Q(398, 100000) + Q(151, 100000) + Q(246, 10**6) < -Q(2, 625) * log2
    p = laws[0][0] * (1 - laws[0][2]) / (1 - m)
    r = laws[2][0] * (1 - laws[2][1]) / (1 - m)
    assert p > Q(9, 10) > Q(5, 6) * (1 + r) and r < Q(1, 40)
    print("The optimized lower estimate is below -2/625 bit.")
    print("The two laws violate the conditional overlap inequality.")


if __name__ == "__main__":
    main()
