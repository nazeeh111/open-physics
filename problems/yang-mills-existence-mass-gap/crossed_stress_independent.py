#!/usr/bin/env python3
"""Independent exact finite checks of the crossed-stress implications.

Run with Python 3.10 or later and the standard library. The finite sign
and transfer examples check algebra, not the continuum Ward input or any
physical gap. The moment control tests the compact-primitive conditions.
"""

from fractions import Fraction as F
from itertools import product
from math import comb, prod


def check(valid, name):
    if not valid:
        raise ArithmeticError(name)


def fold():
    # Each contaminant ignores theta_1 or theta_3. Integration in that
    # coordinate against Haar removes it at every generic Fourier frequency.
    count = negative = imaginary = 0
    for sizes in product(range(1, 5), repeat=3):
        target = prod(sizes)
        real = imag = 0
        for signs in product((-1, 1), repeat=3):
            p, q, r = [a * b for a, b in zip(sizes, signs)]
            eps = prod(signs)
            raw = p * q * r + 7 * q * r
            extra = 3 * p - q
            # A positive 2x2 matrix with this complex off-diagonal entry.
            check(raw**2 + extra**2 < 200**2, "positive matrix domination")
            real += eps * raw
            imag += eps * extra
            negative += int(eps * raw < 0)
            imaginary += int(extra != 0)
        check(real == 8 * target and imag == 0, "folded positivity")
        count += 1
    check(negative > 0 and imaginary > 0, "unfolded control")
    return count, negative, imaginary


def beta_moment(k):
    # The normalized bump proportional to x^6(1-x)^6 on [0,1].
    return prod(F(7 + j, 14 + j) for j in range(k))


def bump_moment(a, b, k):
    return sum(comb(k, j) * a ** (k - j) * b**j * beta_moment(j) for j in range(k + 1))


def primitive():
    checked = 0
    for index, base, power in product(range(1, 30), (1, 3, 7), (1, 2, 3, 10)):
        delta = F(1, index)
        # The underlying u is base plus 1/4 of a beta variable.
        weights = [bump_moment(base + j * delta / 3, F(1, 4), 2) for j in range(4)]
        # Chi is a shifted bump, supported in [3/4,5/6].
        km = [
            sum(
                (-1) ** j
                * comb(3, j)
                * weights[j]
                * bump_moment(F(3, 4) - F(j, 3), F(1, 12), k)
                for j in range(3)
            )
            for k in range(3)
        ]
        check(km[0] == weights[3] and km[0] > 0, "stencil zeroth moment")
        # Match an asymmetric target in scaled coordinates x=s/delta.
        phi = [beta_moment(k + power) for k in range(3)]
        c = phi[0] / km[0]
        residual = [y - c * z for y, z in zip(phi, km)]
        a = -residual[1]
        b = (residual[2] + 2 * beta_moment(1) * a) / 2
        first = [0, -1, -2 * beta_moment(1)]
        second = [0, 0, 2]
        remainder = [residual[k] - a * first[k] - b * second[k] for k in range(3)]
        # Each of the first three primitives vanishes at the right endpoint.
        for p in range(3):
            check(
                sum(comb(p, k) * (-1) ** k * remainder[k] for k in range(p + 1)) == 0,
                "triple primitive boundary",
            )
        check(c >= 0 and max(abs(c), abs(a), abs(b)) <= 10, "moment controls")
        checked += 1
    return checked


def charges():
    # Test the local tensor symbols on scalar exponentials and Maxwell
    # potentials. In the scalar case the two frequencies have equal length.
    grid = list(product((-2, -1, 1, 2), repeat=4))
    count = bad = 0
    for j, p in enumerate(grid):
        q = tuple(reversed(p))
        total = [x + y for x, y in zip(p, q)]
        squared = sum(x * x for x in p)
        inner = sum(x * y for x, y in zip(p, q))
        norm = sum(x * x for x in total)
        stress = [
            [
                p[a] * q[b]
                + p[b] * q[a]
                - int(a == b) * (inner + squared)
                + F(int(a == b) * norm - total[a] * total[b], 3)
                for b in range(4)
            ]
            for a in range(4)
        ]
        check(sum(stress[a][a] for a in range(4)) == -2 * squared, "improved trace")
        check(
            all(sum(total[a] * stress[a][b] for a in range(4)) == 0 for b in range(4)),
            "scalar conservation",
        )
        # Potential A_a = c_a exp(p.x), omitting its common exponential.
        c = grid[(j + 17) % len(grid)]

        def field(i, k, p=p, c=c):
            return p[i] * c[k] - p[k] * c[i]

        for i, k, b in product(range(4), repeat=3):
            first = -p[i] * field(b, k)
            second = p[k] * field(b, i)
            target = -p[b] * field(i, k)
            check(first + second == target, "Maxwell contact")
            bad += int(first - second != target)
        count += 1
    check(bad > 0, "contact sign control")
    return count, bad


def signed_transfer():
    checked = wrong = 0
    for a, buffer, cut in product(
        (F(-4, 5), F(4, 5), F(-8, 9), F(1)), range(1, 5), range(9)
    ):
        increments = [F(1, 3**j) for j in range(cut + 1)]
        times = [j + buffer + 1 for j in range(cut + 1)]
        local = [a**t * (1 - a * a) * f for t, f in zip(times, increments)]
        total = sum(a ** (-t) * v for t, v in zip(times, local))
        naive = sum(abs(a) ** (-t) * v for t, v in zip(times, local))
        shifted = a ** times[-1] * sum(increments)
        check(
            total == a ** (-times[-1]) * (1 - a * a) * shifted, "inverse reconstruction"
        )
        wrong += int(naive != total)
        checked += 1
    check(wrong > 0, "negative branch control")
    return checked, wrong


if __name__ == "__main__":
    print("folds, raw negative signs, raw nonzero imaginary", fold())
    print("primitive moment systems", primitive())
    print("scalar pairs and incorrect contact sign failures", charges())
    print("inverse reconstruction and absolute-sign failures", signed_transfer())
