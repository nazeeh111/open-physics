"""Rational stress tests of the replacement by triples and simultaneous availability.
Use python3 -BSO triples.py. The clearance tests use synthetic local configurations.
"""

from fractions import Fraction as Q
from itertools import product
from math import comb


def need(ok, *hint):
    if not ok:
        raise ArithmeticError(hint)


def target_identity():
    coeff_checks = 0
    lam_set = [Q(1, 3), Q(1, 2), Q(2, 3), Q(138, 413), Q(275, 413), Q(1, 3) + Q(1, 3 * 10**500)]
    for lam, w, sig, t3 in product(lam_set, (-1, 0, 1), (-1, 0, 1), (0, 1)):
        p = (Q(1), Q(0), 3 * lam - 1)
        need(0 <= p[2] <= 1 and sum(p) == 3 * lam)
        for first in (0, 1):
            second = 1 + w * sig - first
            if second not in (0, 1):
                continue
            # Coefficients of logs in the error after subtracting
            # 2*w*sig*f(z1) and the charge from the free third label.
            t = (first, second, t3)
            e = [2 * (tj - lam) for tj in t]
            e[0] -= 2 * w * sig
            e[2] -= 2 * (t3 - p[2])
            need(sum(e) == 0 and abs(e[1]) <= 2 and abs(e[2]) <= 2)
            # Alternate expression from the target shifts of all three.
            drift = [2 * (v - lam) for v in p]
            drift[0] += 2 * (first - 1 - w * sig)
            drift[1] += 2 * second
            need(e == drift)
            coeff_checks += 1
    print("target identities and both choices in the zero mode", coeff_checks)


def triples():
    T = 1024
    sample = []
    for i in range(-10, 11):
        u = Q(1, T ** (85 + i % 8))
        D = u * T**16
        w = T**8 * u
        t = Q(i, 64) + w / 2
        points = [(t, u), (t + w / 3, 3 * u / 2), (t - w / 3, 5 * u / 4)]
        need(all(xx // w == t // w and u <= y < 2 * u for xx, y in points))
        if sample:
            need(sample[-1][0] + sample[-1][1] < t - D)
        sample.append((t, D, w, points))
    need(sum(e[1] for e in sample) < 2)
    tests = [(Q(i), Q(1, 8)) for i in (-20, -5, 0, 2, 32)]
    for t, D, w, points in sample:
        tests.extend([(t + D * l, points[0][1]) for l in (-2, 0, 2)])
    exceptional = ordinary = far = 0
    for x, h in tests:
        exceptions = 0
        remote = x * x + h * h >= 100
        for t, D, w, points in sample:
            squared = [(x - a) ** 2 + b * b + h * h for a, b in points]
            if abs(x - t) <= D:
                exceptions += 1
            for b in squared[1:]:
                ratio = max(squared[0], b) / min(squared[0], b)
                # |log d1-log d2| <= (ratio-1)/2, or <= 9 log T
                # by direct comparison in the exceptional interval.
                U = (ratio - 1) / 2
                if abs(x - t) <= D:
                    need(ratio <= T**18)
                    exceptional += 1
                else:
                    need(U * abs(x - t) <= 4 * w)
                    ordinary += 1
                if remote:
                    need(U**2 * (x * x + h * h) <= 16 * w * w)
                    far += 1
        need(exceptions <= 1)
    print(
        "partner displacements, exceptional, ordinary and far subset",
        exceptional,
        ordinary,
        far,
    )


def colors():
    tested = 0
    # For a single fixed box and c*T colors take r=1/(2*c*T) as the
    # chance of selection. Check an exact bound on a dyadic block
    # of 2*c*T trials, then raise to the number of blocks symbolically.
    for t, c in product((32, 128, 512), (1, 2, 7)):
        L = 2 * c * t
        fail = Q(L - 1, L)
        need(fail**L < Q(1, 2))
        n = t**4
        # P(X <= 2) <= (1+n+binom(n,2)) (1-r)^(n-2).
        # Test union bound against as many as 2^(2t) boxes.
        blocks = (n - 2) // L
        need((1 + n + comb(n, 2)).bit_length() + 2 * t < blocks)
        tested += 1
    print("three-copy availability examples", tested)


if __name__ == "__main__":
    target_identity()
    triples()
    colors()
