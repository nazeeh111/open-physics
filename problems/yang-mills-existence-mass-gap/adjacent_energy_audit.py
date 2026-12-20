#!/usr/bin/env python3
"""Independent checks of adjacent-energy.tex using the Python standard library.

The first check uses conditional Wilson laws on two disjoint SU(2) link
neighborhoods. The other checks use exact rational spectral examples.
None estimates an infinite-volume Yang--Mills threshold.
"""

from fractions import Fraction as Q
from math import comb, cos, exp, fsum, pi, sin


def tilted_integral(end, tilt):
    """Integrate sin(t)^2 exp(-tilt cos(t)) from 0 to end by a power series."""
    # J[j] is the integral of cos(t)^j. Integrate by parts and use
    # sin(t)^2 cos(t)^j = cos(t)^j - cos(t)^(j+2).
    s, c = sin(end), cos(end)
    moments = [end, s]
    for j in range(2, 66):
        moments.append((s * c ** (j - 1) + (j - 1) * moments[j - 2]) / j)
    terms, coefficient = [], 1.0
    for j in range(64):
        terms.append(coefficient * (moments[j] - moments[j + 2]))
        coefficient *= -tilt / (j + 1)
    return fsum(terms)


def numerical_mass(start, end, tilt, panels=2048):
    """Evaluate the conditional weight independently by composite Simpson integration."""
    step = (end - start) / panels

    def weight(t):
        return sin(t) ** 2 * exp(-tilt * cos(t))

    interior = fsum((4 if i % 2 else 2) * weight(start + i * step)
                    for i in range(1, panels))
    return (weight(start) + interior + weight(end)) * step / 3


def wilson_bit():
    # Fix the complement so the six staples of one spatial link are +/-I.
    # Choose the measured plaquette with positive staple. Each opposite
    # parallel link can set one sign. The SU(2) Haar coordinate
    # x = Re Tr(U)/2 = -cos(t) has radial weight sin(t)^2. The conditional
    # Wilson weight at beta=1/2 multiplies it by exp(tilt*x).
    outcomes = []
    for positive in range(1, 7):
        tilt = (2 * positive - 6) / 2
        total = tilted_integral(pi, tilt)
        for scaled_mark in (-0.75, -0.25, 0, 0.25, 0.75):
            target = (1 + scaled_mark) / 2
            lo, hi = 0.0, pi
            for _ in range(55):
                mid = (lo + hi) / 2
                if tilted_integral(mid, tilt) < target * total:
                    lo = mid
                else:
                    hi = mid
            yes = numerical_mass(0, hi, tilt)
            no = numerical_mass(hi, pi, tilt)
            outcomes.append((scaled_mark, yes / (yes + no)))
    # Two disjoint stars have a product conditional density. Integrate the
    # disagreeing rectangles and compare to the claimed product of marks.
    error = max(abs(1 - 2 * (a * (1 - b) + (1 - a) * b) - x * y)
                for x, a in outcomes for y, b in outcomes)
    assert error < 2e-10
    print(f"SU(2) conditional pairs {len(outcomes)**2}, largest error {error:.3g}")


def graph_core():
    # Excited energies j>=1. Add a separate unconstrained vacuum. The
    # finite sequences summing to zero in the excited coordinates are norm
    # dense but miss e_1 in graph norm. For g=3/2, Cauchy--Schwarz gives
    # |v_1|^2 <= sum_{j>=2} 1/w_j * sum_{j>=2} w_j |v_j|^2, w_j=j(j-g).
    # The reciprocal sum is <= 1 + sum_{j>=3} 2/(j(j-1)) = 2.
    # Thus the gap inequality holds on this subspace despite E=1.
    g = Q(3, 2)
    assert 1 - g < 0
    for n in (2, 4, 16, 64, 256, 1024):
        tail = range(2, n + 2)
        weights = [j * (j - g) for j in tail]
        assert sum(1 / w for w in weights) <= 2
        # Approximate e_1 by e_1 - (e_2+...+e_{n+1})/n.
        error = Q(1, n)
        graph_error = error + Q(sum(j * j for j in tail), n * n)
        assert graph_error > Q(n, 3)
        assert 1 - g + sum(weights) / n**2 >= 0
    print("norm-dense restriction passes at 3/2 while the positive edge is 1")


def singular_mixture():
    # On X=[0,1], pi=Lebesgue, take lambda the middle-thirds Cantor law.
    # X has the same distribution as (X'+2B)/3 for an independent copy
    # X' and fair bit B. Compute the moments directly from that recurrence.
    moments = [Q(1)]
    for j in range(1, 5):
        numerator = sum(comb(j, i) * 2 ** (j - i) * moments[i] for i in range(j))
        moments.append(numerator / (2 * (3**j - 1)))

    # One excitation E=1+x, g=3/2. Test the unit amplitude and then
    # P(E)=2-E. The first average hides the forbidden interval.
    def residual(k):
        return (moments[k] - moments[k + 1]) / 2 - moments[k + 2]

    raw = residual(0)
    filtered = raw - 2 * residual(1) + residual(2)
    assert raw == -Q(1, 8) and filtered == Q(43, 320)
    print(f"singular continuous mixture, unfiltered {raw}, filtered {filtered}")


def null_character():
    # Uniform pi on [0,1], target chi=1, diagonal functions d_i=x^i,
    # normalized preparation proportional to x^(k^3), excitation E=1+x.
    # With witness amplitude 1, b=g=2, the only feasible character has
    # pi-mass zero. No L^2 preparation attains the limiting value.
    for k in range(1, 33):
        a = 2 * k**3 + 1

        def moment(j):
            return Q(a, a + j)

        error = sum(1 - 2 * moment(i) + moment(2 * i) for i in range(1, k + 1))
        assert 0 < error < Q(1, k)
        q1 = 1 + moment(1)
        q2 = 1 + 2 * moment(1) + moment(2)
        assert 2 * q1 - q2 == Q(2, a + 2)
        # Data amplitudes x^j. The same preparation serves every constraint.
        worst = max([2 - q1] + [moment(2 * j) - moment(2 * j + 2) for j in range(k)])
        assert 0 < worst == Q(2, a + 2)
    print(f"zero-mass character, k={k}, common maximum {worst}, infimum 0")


if __name__ == "__main__":
    wilson_bit()
    graph_core()
    singular_mixture()
    null_character()
