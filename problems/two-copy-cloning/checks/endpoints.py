#!/usr/bin/env python3
"""Why one cannot drop the character restriction in both endpoint sums.

The Bell-array example is described in ROUTES.md. Complex pairs (a,b)
encode a + b i sqrt(7). Only the comparison of the two scores uses a
square root, bounded below and above by rational numbers.
"""
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("Use ordinary Python without -O.")


def add(*ts):
    return tuple(map(sum, zip(*ts, strict=True)))


def scale(c, p):
    return tuple(c * a for a in p)


def conjugate(p):
    return p[0], -p[1]


def mul(p, q):
    a, b = p
    c, d = q
    return a*c - 7*b*d, a*d + b*c


def abs2(p):
    return mul(p, conjugate(p))[0]


def main():
    one = (1, 0)
    z = F(3, 4), F(1, 4)
    assert abs2(z) == 1
    inputs = range(4)
    left = (1, -1, 1, 1)
    right = (1, 1, 1, -1)
    z2 = mul(z, z)
    payoff = (0, 0)
    for i in inputs:
        for j in inputs:
            a = z2 if i == 3 else one
            b = z2 if j == 1 else one
            payoff = add(payoff, scale((2 * int(i == j) - 1) * left[i] * right[j], mul(a, b)))
    assert payoff == (F(103, 32), F(-75, 32))
    assert abs2(payoff) == F(781, 16)

    # Both selected row and selected column have this common sum
    # of four rotations, before multiplication by exp(i delta/2).
    avg = add(scale(3, conjugate(z)), conjugate(z2))
    assert abs2(avg) / 16 == F(29, 32)
    assert mul(payoff, mul(avg, avg))[0] == -F(3137, 32)

    # The cubic is strictly increasing on [5, infinity).
    p = lambda x: x**3 - 2*x**2 - 17*x + 2
    s0, s1 = F(519704, 100000), F(519705, 100000)
    assert p(s0) < 0 < p(s1)
    r0, r1 = F(27946, 1000), F(27947, 1000)
    assert r0**2 < 781 < r1**2
    lower = r0 / 16 + 16 * F(29, 32) / (s1 - 1)
    upper = r1 / 16 + 16 * (F(29, 64) + F(3137, 256) / r0) / (s0 - 1)
    assert lower > F(5201, 1000) > s1
    assert upper < F(5146, 1000) < s0
    print("Relaxed expression exceeds 5.201. Full expression is below 5.146.")


if __name__ == "__main__":
    main()
