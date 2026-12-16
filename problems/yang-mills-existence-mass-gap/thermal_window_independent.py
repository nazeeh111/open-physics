#!/usr/bin/env python3
"""Independent convolution, truncation and bridge controls for thermal-window.

Run with python3 thermal_window_independent.py. No third-party packages.
The circular Fourier computations are numerical discriminating checks.
The finite matrix-group and arithmetic computations are exact.
"""

from fractions import Fraction as F
from itertools import product
from math import ceil, cos, exp, fsum, log, pi, sqrt


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def log_i0(x):
    """Scaled circle quadrature for log I_0(x)."""
    grid = 512
    return x + log(
        fsum(exp(x * (cos(2 * pi * i / grid) - 1)) for i in range(grid)) / grid
    )


def two_step():
    # Integrating the circle phase leaves the length of a sum of two vectors.
    largest = -1e9
    count = 0
    for s, ratio in product((8, 32, 128), (0.5, 0.8, 1.0, 1.5, 2.0)):
        t = ratio * s
        reduced = s * t / (s + t)
        fixed = log_i0(reduced) - log_i0(s) - log_i0(t)
        for j in range(101):
            chord = cos(pi * j / 100)
            length = sqrt(max(0.0, s * s + t * t + 2 * s * t * chord))
            cost = (s + t) * (log_i0(length) - reduced * chord + fixed)
            largest = max(largest, cost)
            count += 1
    check(0 < largest < 5, "two-step convolution")
    return count, largest


def ratios(beta, highest):
    # Integration by parts gives I_{j-1}-I_{j+1}=2j I_j/beta.
    # Bound the initial tail ratio by positivity, then recurse downwards.
    cutoff = max(highest + 32, ceil(15 * sqrt(beta)))
    lo, hi = 0.0, beta / (2 * (cutoff + 1))
    result = []
    for j in range(cutoff, 0, -1):
        lo, hi = 1 / (2 * j / beta + hi), 1 / (2 * j / beta + lo)
        if j <= highest:
            check(hi - lo < 1e-10, "terminal ratio sensitivity")
            result.append((hi + lo) / 2)
    return result[::-1]


def many_steps():
    worst = 0.0
    chart = 0.0
    count = 0
    for coarse, h in product((8, 32, 64), (2, 3, 11, 127, 1024, 32767)):
        beta = h * coarse
        coeff = [1.0]
        cumulant = 0.0
        for ratio in ratios(beta, ceil(12 * sqrt(coarse))):
            cumulant += log(ratio)
            coeff.append(exp(h * cumulant))
        diff = 2 * fsum(
            abs(x - exp(-j * j / (2 * coarse))) for j, x in enumerate(coeff[1:], 1)
        )
        worst = max(worst, diff * beta / sqrt(coarse))
        for scale in (0.0, 0.2, 0.5, 1.0, 1.5, 2.0):
            angle = scale / sqrt(coarse)
            density = 1 + 2 * fsum(
                x * cos(j * angle) for j, x in enumerate(coeff[1:], 1)
            )
            ratio = log(density) - coarse * cos(angle) + log_i0(coarse)
            chart = max(chart, abs(coarse * ratio))
            count += 1
    check(0 < worst < 5 and 0 < chart < 5, "coarse heat comparison")
    return count, worst, chart


def bridge():
    # Dihedral group of order ten, written in rotations and reflection bits.
    group = list(product(range(5), range(2)))

    def mul(x, y):
        return ((x[0] + (-1) ** x[1] * y[0]) % 5, x[1] ^ y[1])

    def inv(x):
        return ((-((-1) ** x[1]) * x[0]) % 5, x[1])

    def diff(x, y):
        return mul(inv(x), y)

    def powers(central):
        def k(x):
            if x[1]:
                return 2 if central else 2 + x[0]
            return [11, 7, 3, 3, 7][x[0]]

        result = [{g: int(g == (0, 0)) for g in group}]
        for _ in range(9):
            result.append(
                {g: sum(result[-1][u] * k(diff(u, g)) for u in group) for g in group}
            )
        return result

    def mismatches(kernel):
        bad = 0
        for h in (2, 3, 6, 9):
            for j in range(1, h):
                for w, u in product(group, repeat=2):
                    v = mul(w, inv(u))
                    original = kernel[j][u] * kernel[h - j][diff(u, w)]
                    reflected = kernel[h - j][v] * kernel[j][diff(v, w)]
                    bad += int(original != reflected)
        return bad

    good = mismatches(powers(True))
    bad = mismatches(powers(False))
    check(good == 0 and bad > 0, "centrality of the bridge increments")
    return good, bad


def seam():
    # Exact triangular change with two nontrivial root data and a nonlinear defect.
    cases = 0
    for m in range(1, 30):
        for a0 in range(1, m + 1):
            x = [F((j + 1) ** 2, 19 * (j + 3)) for j in range(m)]
            shift = F(1, 11) - F(3, 13)
            defect = x[0] * shift + shift**2
            x.append(x[0] + shift + defect)
            y = [v - F(max(j - m + a0, 0), a0) * defect for j, v in enumerate(x)]
            check(y[0] == x[0] and y[m] == y[0] + shift, "seam closure")

            def energy(z):
                return sum((z[i + 1] - z[i]) ** 2 for i in range(len(z) - 1))

            err = energy(x) - energy(y)
            check(
                a0 * err == 2 * defect * (y[m] - y[m - a0]) + defect**2, "primed cost"
            )
            cases += 1
    return cases


if __name__ == "__main__":
    print("balanced circle grid, maximum scaled upper cost", two_step())
    print("coarse circle grid, Fourier and local log comparisons", many_steps())
    print("dihedral bridge mismatches, central and noncentral", bridge())
    print("nonlinear seam cases", seam())
