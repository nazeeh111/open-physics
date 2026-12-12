#!/usr/bin/env python3
"""Finite exact tests for thermal-curvature.tex, using only rational arithmetic.

The eigenvalues of one transfer step are 2**(-h), so the energies are
h log(2) in reference units.  Ratios, midpoint estimates and time differences
can be checked without any floating-point logarithms.
"""
from fractions import Fraction as Q
from itertools import product


def matrix_product(left, right):
    columns = tuple(zip(*right))
    return tuple(tuple(sum(a * b for a, b in zip(row, col)) for col in columns)
                 for row in left)


def diagonal(entries):
    return tuple(tuple(value if i == j else 0 for j in range(len(entries)))
                 for i, value in enumerate(entries))


def trace(*operators):
    result = operators[0]
    for op in operators[1:]:
        result = matrix_product(result, op)
    return sum(row[i] for i, row in enumerate(result))


def verify(probe, levels, period, width, shift, step, phases):
    """Compare direct operator words with a different diagonal computation."""
    ix = range(len(levels))
    assert 0 < 4 * width < period and period % 4 == 0
    mid = period // 2
    assert mid + 2 * step < period - 2 * width

    def power(n):
        return tuple(Q(2) ** (-h * n) for h in levels)

    def transfer(n):
        return diagonal(power(n))

    def z(n):
        return sum(power(n))

    norm = z(period)
    curvature = z(period + shift) * z(period - shift) / norm**2 - 1
    prob = tuple(r / norm for r in power(period))
    mean = sum(p * h for p, h in zip(prob, levels))
    variance = sum(p * (h - mean) ** 2 for p, h in zip(prob, levels))
    # log 2 < 7/10, using the first four positive terms of exp(7/10).
    # The convenient stronger bound below holds for this integral grid.
    assert curvature >= (Q(7, 10) * shift)**2 * variance

    dual = tuple(zip(*probe))
    fourth = trace(dual, probe, dual, probe, transfer(period - 4 * width)) / norm
    a = matrix_product(probe, transfer(period // 4 - width))
    gram = matrix_product(tuple(zip(*a)), a)
    assert trace(gram, gram) / norm <= fourth
    phase_operator = diagonal(phases)
    seam = trace(phase_operator, transfer(period)) / norm
    shift_variance = 1 - seam**2
    assert shift_variance == sum(p * (u - seam)**2 for p, u in zip(prob, phases))

    def raw(t):
        return trace(dual, transfer(t), probe,
                     transfer(period - 2 * width - t)) / norm

    def difference(t, sign=0, moved=False):
        before = power(period - 2 * width - t)
        after = power(t)
        displacement = power(step)
        result = Q(0)
        for i, j in product(ix, repeat=2):
            if sign and sign * (levels[j] - levels[i]) <= 0:
                continue
            factor = (1 - displacement[j] / displacement[i])**2
            if moved:
                factor *= (phases[j] - phases[i])**2
            result += before[i] * after[j] * probe[j][i]**2 * factor
        return result / norm

    assert raw(1) - 2 * raw(1 + step) + raw(1 + 2 * step) == difference(1)
    assert difference(1) == difference(1, 1) + difference(1, -1)
    assert difference(2, 1)**2 <= difference(1, 1) * difference(3, 1)
    plus = difference(mid, 1)
    assert plus**2 * shift**2 <= 4 * step**2 * curvature * fourth
    assert difference(mid, 1, True)**2 <= 16 * shift_variance * fourth
    # Check each weighted end of the transition independently.
    left = power(period - 2 * width - mid)
    right = power(mid)
    for endpoint in (0, 1):
        weighted = sum(left[i] * right[j] * probe[j][i]**2 *
                       abs(levels[(i, j)[endpoint]] - mean)
                       for i, j in product(ix, repeat=2)
                       if levels[i] <= levels[j]) / norm
        assert weighted**2 <= fourth * variance

    # Negative transitions are bounded by the reverse orientation, with
    # the last bound retaining the exact discrete maximum over test gaps.
    reverse = trace(probe, transfer(1), dual, transfer(period - 2 * width - 1)) / norm
    room = period - 2 * width - 2 - 2 * step
    loss = max((1 - Q(2)**(-d * step))**2 * Q(2)**(-room * d)
               for d in range(1, max(levels) - min(levels) + 2))
    assert difference(1, -1) <= reverse * loss
    # Would using the *full* midpoint instead of the upward part fail?
    return difference(mid)**2 * shift**2 > 4 * step**2 * curvature * fourth


def lower_edge_controls():
    # g equal-weight ground states, one excitation of energy log 2.
    # The flip has amplitude sqrt(g); g is a square for each case below.
    for length in range(12, 64, 4):
        tiny = Q(2)**(-length)
        for g in (1, 2**length):
            z = g + tiny
            curvature = (g + 2 * tiny) * (g + tiny / 2) / z**2 - 1
            assert curvature == Q(g, 2) * tiny / z**2
            positive_lag_one = Q(g, 2) / z
            fourth = g**2 * (1 + 16 * tiny) / z
            plus = Q(g, 4) * Q(2)**(-length // 2) / z
            assert Q(1, 3) < positive_lag_one < Q(1, 2)
            assert plus**2 <= 4 * fourth * curvature
            assert Q(1, 8) <= curvature * g / tiny <= Q(1, 2)
            assert Q(1, 2) <= fourth / g <= 2
            if g > 1:
                assert plus**2 > 4 * curvature  # erasing the fourth moment fails
    # Tensor an invisible two-level system with gap log(1+1/length).
    # The normalized moments are unchanged. The partition curvature
    # decays only quadratically.
    for length in (12, 24, 48):
        rate = Q(length, length + 1)
        z = 1 + rate**length
        curvature = (1 + rate**(length-1)) * (1 + rate**(length+1)) / z**2 - 1
        assert Q(1, 10) < curvature * length * (length + 1) <= Q(1, 4)
        blank = diagonal((1, rate**2))
        assert trace(blank, diagonal((1, rate**3)), blank,
                     diagonal((1, rate**(length - 7)))) == z
        for eigenvalues in ((1, rate), (1, rate, Q(1, 2), rate / 2)):
            for order in (1, 2, 3, 5):
                polynomial = Q(0)
                coefficient = 1
                for k in range(2 * order + 1):
                    shift = k - order
                    left = sum(r**(length + shift) for r in eigenvalues)
                    right = sum(r**(length - shift) for r in eigenvalues)
                    polynomial += (-1)**k * coefficient * left * right
                    coefficient = coefficient * (2 * order - k) // (k + 1)
                direct = sum((x*y)**length * (Q(x)/y + Q(y)/x - 2)**order
                             for x, y in product(eigenvalues, repeat=2))
                assert polynomial == direct and direct >= 0
                if len(eigenvalues) == 2:
                    assert direct == 2 * rate**length / (length * (length+1))**order


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions for the certificate checks.")
    count = 0
    invalid_midpoints = 0
    for levels, setup in product(((0, 0), (0, 1), (-1, 2), (1, 4)),
                                 ((12, 1, 1, 1), (16, 2, 2, 1))):
        for entries in product(range(-2, 3), repeat=4):
            probe = (entries[:2], entries[2:])
            invalid_midpoints += verify(probe, levels, *setup, (1, -1))
            count += 1
    # Distinct noncommuting Gram matrices with and without repeated energies.
    for k in range(128):
        entries = tuple(Q((k * (2 * j + 1) + j * j + 3) % 17 - 8, j % 3 + 1)
                        for j in range(9))
        probe = tuple(entries[j:j+3] for j in range(0, 9, 3))
        levels = (-2, k % 2, 1 + k % 5)
        invalid_midpoints += verify(probe, levels, 20, 2, 3, 2, (1, -1, 1))
        count += 1
    assert invalid_midpoints > 0
    lower_edge_controls()
    print(f"{count} exact transfer cases passed")
    print(f"{invalid_midpoints} counterexamples to the unrestricted midpoint substitution")
    print("26 degeneracy controls and 3 spectator controls passed")
    print("24 signed partition finite differences agreed with positive moments")


if __name__ == "__main__":
    main()
