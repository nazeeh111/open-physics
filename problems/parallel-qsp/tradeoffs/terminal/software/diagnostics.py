"""Finite input statistics of Theorem 1.1. All computations are rational.

Import endpoint_data for use on compressed lists of roots. Supply each
entry as (real part, imaginary part, multiplicity). The two coordinates
and all depths must be ints, Fractions or rational strings. The output
at each endpoint gives the inclusive band count, inclusive disk count
at the requested intermediate depth, count per factor, fractional part,
signed exterior slope per factor, and outer second inverse moment.

The finite data alone do not decide an asymptotic hypothesis.
"""

from fractions import Fraction as Q
from random import Random
from typing import NamedTuple


class End(NamedTuple):
    band: int
    disk: int
    per_factor: Q
    residue: Q
    slope: Q
    second: Q


def _q(x):
    if isinstance(x, bool) or not isinstance(x, (Q, int, str)):
        raise TypeError("Use an integer, Fraction or rational string")
    return Q(x)


def _integer(x):
    if type(x) is not int or x < 1:
        raise ValueError("Expected a positive integer")
    return x


def _cmp(r2, q, s):
    # Compare squared distance r2 to q^(-2s), returning only its sign.
    val = r2**s.denominator * q ** (2 * s.numerator)
    return int(val > 1) - int(val < 1)


def endpoint_data(roots, k, a, s, b):
    """Compute (q, left, right) on the interval [0,1] at 0<a<=s<=b<1."""
    roots = [(_q(x), _q(y), _integer(m)) for x, y, m in roots]
    a, s, b = map(_q, (a, s, b))
    k = _integer(k)
    q = sum(m for x, y, m in roots) // k
    if k < 2 or q < 2 or not 0 < a <= s <= b < 1:
        raise ValueError("Require k,q >= 2 and 0 < a <= s <= b < 1")

    def endpoint(e):
        band = disk = 0
        slope, second = Q(0), Q(0)
        for x, y, m in roots:
            r2 = (x - e) ** 2 + y * y
            if _cmp(r2, q, b) >= 0 and _cmp(r2, q, a) <= 0:
                band += m
            if _cmp(r2, q, s) <= 0:
                disk += m
            else:
                slope += m * (1 - 2 * e) * (x - e) / r2
                second += m / r2
        return End(band, disk, Q(disk, k), Q(disk % k, k), slope / k, second / k)

    return q, endpoint(0), endpoint(1)


def _check(ok, why):
    if not ok:
        raise ArithmeticError(why)


def verify():
    roots = [
        (0, 0, 2),
        ("1/8", 0, 1),
        (0, "1/4", 4),
        ("1/2", 0, 1),
        (1, 0, 4),
        (3, 0, 36),
    ]
    q, left, right = endpoint_data(roots, 3, "1/4", "1/2", "3/4")
    _check(q == 16 and left == End(6, 7, Q(7, 3), Q(1, 3), 6, 4), "left")
    _check(right.band == 1 and right.disk == 4 and right.slope < 0, "right")
    print("q =", q)
    for e, item in enumerate((left, right)):
        print(
            "end",
            e,
            "band",
            item.band,
            "disk",
            item.disk,
            "residue",
            item.residue,
            "slope",
            item.slope,
            "second",
            item.second,
        )
    # All fourth-root cutoffs on this family are rational. The independent
    # expanded list below uses direct distance comparisons.
    rng = Random(235)
    tested = 0
    for ell in range(2, 7):
        for k in range(2, 12):
            n = k * ell**4 + rng.randrange(k)
            roots = []
            remaining = n
            while remaining:
                m = min(remaining, rng.randrange(1, 1 + ell**3))
                x = Q(rng.randrange(-2 * ell, 3 * ell), ell)
                y = Q(rng.randrange(-2 * ell, 2 * ell), ell**2)
                roots.append((x, y, m))
                remaining -= m
            actual = endpoint_data(roots, k, "1/4", "1/2", "3/4")
            reflected = endpoint_data(
                ((1 - x, -y, m) for x, y, m in roots), k, "1/4", "1/2", "3/4"
            )
            _check(actual == (reflected[0], reflected[2], reflected[1]), "reflection")
            for e in (0, 1):
                R = [
                    ((x - e) * (1 - 2 * e), (x - e) ** 2 + y * y)
                    for x, y, m in roots
                    for _ in range(m)
                ]
                disk = sum(r <= Q(1, ell**4) for x, r in R)
                band = sum(Q(1, ell**6) <= r <= Q(1, ell**2) for x, r in R)
                far = [(x, r) for x, r in R if r > Q(1, ell**4)]
                slope = sum((x / r for x, r in far), Q(0)) / k
                second = sum((1 / r for x, r in far), Q(0)) / k
                ref = End(band, disk, Q(disk, k), Q(disk, k) % 1, slope, second)
                _check(ref == actual[e + 1], "expanded comparison")
                tested += 1
    print(tested, "independent expanded endpoint comparisons")


if __name__ == "__main__":
    verify()
