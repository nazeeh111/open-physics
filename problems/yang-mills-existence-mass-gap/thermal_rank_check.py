"""Exact finite checks for Thermal rank and separated measurements.

Run with Python 3.10+ and its standard library.  All tests use integers
or fractions.  These computations make no inference to the continuum.
"""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, prod


def cycle_lengths(perm):
    remaining = set(range(len(perm)))
    lengths = []
    while remaining:
        i = min(remaining)
        length = 0
        while i in remaining:
            remaining.remove(i)
            i = perm[i]
            length += 1
        lengths.append(length)
    return tuple(lengths)


def check_distinct():
    cycles = {
        r: tuple(cycle_lengths(p) for p in permutations(range(r)))
        for r in range(1, 7)
    }
    spectra = trials = signed = collisions = 0
    for n in range(1, 8):
        for weights in combinations_with_replacement(range(1, 6), n):
            spectra += 1
            total = sum(weights)
            moments = [sum(w**j for w in weights) for j in range(n + 2)]
            distinct = [1]
            for r in range(1, n + 2):
                trials += 1
                # Numerators over total**r. Distinct labels remain separate
                # even if several of the input weights coincide.
                count = factorial(r) * sum(
                    prod(choice) for choice in combinations(weights, r)
                )
                recurrence = sum(
                    (-1) ** (j - 1)
                    * factorial(r - 1) // factorial(r - j)
                    * moments[j] * distinct[r - j]
                    for j in range(1, r + 1)
                )
                assert count == recurrence
                distinct.append(count)
                if r in cycles:
                    signed += 1
                    expansion = sum(
                        (-1) ** (r - len(parts)) * prod(moments[j] for j in parts)
                        for parts in cycles[r]
                    )
                    assert count == expansion
                assert sum(weights[:max(0, n-r)]) ** r <= count <= total ** r
                for k in range(1, r):
                    tail = sum(weights[:n-k])
                    assert count <= comb(r, k) * total**k * tail ** (r-k)
                if r == 2 and count and len(set(weights)) == 1:
                    collisions += 1
                    # Merging a degenerate level to a single label predicts D_2=0.
                    assert count == n * (n-1) * weights[0]**2
    return spectra, trials, signed, collisions


def check_bernoulli():
    # Each orbit with fixed number of successes is tested exactly.
    # E[(J/n)^k] - E[(J)_k/(n)_k] is bounded by the collision price
    # pointwise in J, hence also under any law on n binary variables.
    trials = necessary = 0
    for n in range(1, 41):
        for j in range(n + 1):
            for k in range(1, min(n, 10) + 1):
                delta = Fraction(j, n) ** k - Fraction(comb(j, k), comb(n, k))
                assert 0 <= delta <= Fraction(comb(k, 2), n)
                necessary += int(delta > 0)
                trials += 1
    return trials, necessary


def transpose(a):
    return tuple(zip(*a))


def matmul(a, b):
    return tuple(
        tuple(sum(x*y for x, y in zip(row, col)) for col in transpose(b))
        for row in a
    )


def check_thermal_cut():
    # Transfer eigenvalues are 2**(-E). Each trace is multiplied by Z(L).
    # The insertion need not be symmetric, positive or commuting with H.
    trials = 0
    for entries in product(range(-2, 3), repeat=4):
        w = (entries[:2], entries[2:])
        g = matmul(transpose(w), w)
        square = matmul(g, g)
        for e in (1, 2, 4):
            for L, width, t in ((14, 1, 2), (20, 2, 4), (30, 3, 6)):
                trials += 1
                p = Fraction(1, 2**e)
                fourth = square[0][0] + square[1][1] * p**(L-4*width)
                initial = g[1][1] * p**(L-2*width)
                assert initial**2 <= fourth * p**L
                # Keep only the initial excited column and E_j - E_i >= -1.
                restricted = p**(L-2*width) * (
                    w[1][1]**2 + int(e <= 1) * w[0][1]**2 * p**(-t)
                )
                assert restricted**2 <= 2**(2*t) * fourth * p**L
                # The dropped downward tail is compared with the reverse end.
                if e > 1:
                    drop = w[0][1]**2 * p**(L-2*width-t)
                    reverse = w[0][1]**2 * p**2
                    assert drop <= reverse * Fraction(1, 2**(L-2*width-2-t))
    return trials


def main():
    spectra, trials, signed, collisions = check_distinct()
    print(f"{spectra} spectra, {trials} recurrences and tails, {signed} permutation sums")
    print(f"{collisions} cases where merging a degenerate level fails")
    trials, necessary = check_bernoulli()
    print(f"{trials} Bernoulli cases, {necessary} requiring a collision allowance")
    print(f"{check_thermal_cut()} two-state transfer checks")


if __name__ == "__main__":
    main()
