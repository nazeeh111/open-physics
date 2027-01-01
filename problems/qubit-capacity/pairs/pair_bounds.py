"""Exact scalar curvature test for the two-site entropy inequality.

Run with Python 3. The positive factors h, g, w, s below clear all
denominators of the rational lower bound in the paper.
"""

from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run checks with Python assertions enabled.")


def plus(*polys):
    return [sum(p[i] for p in polys if i < len(p)) for i in range(max(map(len, polys)))]


def times(*polys):
    result = [1]
    for poly in polys:
        out = [0] * (len(result) + len(poly) - 1)
        for i, p in enumerate(result):
            for j, q in enumerate(poly):
                out[i + j] += p * q
        result = out
    return result


def power(p, n):
    return times(*([p] * n))


def certificate(t, kappa):
    alpha = t * t
    A, b = (1 + 3 * alpha) / 4, (1 - alpha) / 4
    d = (1 - t) ** 2 / 4
    a, c = A - d, b - d
    assert c == t * (1 - t) / 2
    # ln 2 = 2 atanh(1/3), bounding the omitted geometric tail.
    z = F(1, 3)
    log2upper = 2 * sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(5)) + 2 * z**11 / (
        11 * (1 - z * z)
    )
    assert 40 * c * c > F(694, 1000) * t > log2upper * t
    # Substitute x/y for the scalar argument, covering [0,1], [1,2], [2,infinity).
    for x, y in (([0, 1], [1, 1]), ([1, 2], [1, 1]), ([2, 1], [1])):
        h = plus(times([d], y), times([a], x))
        g = plus(times([d], y), times([c], x))
        w = plus(x, y)
        s = plus(times([A], y), times([b], x))
        r = plus(times([A], y), times([-b], x))
        positive = plus(
            times([4 * d - kappa], h, g, w),
            times([a * d], y, g, w),
            times([3 * c * d], y, h, w),
            times([F(1, 20)], y, h, g),
        )
        upper = plus(
            *(
                times(
                    [F(1, (2 * j + 1) * (2 * j + 3))], power(r, 2 * j), power(s, 6 - 2 * j)
                )
                for j in range(3)
            ),
            times([F(1, 14)], power(r, 6)),
        )
        coeff = plus(
            times(positive, power(s, 7)), times([-2 * alpha**2], y, h, g, w, upper)
        )
        assert len(coeff) == 11 and min(coeff) > 0
        print(t, kappa, x, y, len(coeff), "strictly positive polynomial coefficients")


if __name__ == "__main__":
    certificate(F(677, 1000), F(3, 10000))
    certificate(F(10127, 15000), F(1, 250))
