#!/usr/bin/env python3
"""Exact controls for Low energy multiplicities from periodic Wilson correlations.

Synthetic finite systems test the inequalities, symmetries and powers.
They are not simulations of a calibrated four-dimensional Wilson law.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod


def signed_weights():
    # Elementary endpoint laws. The common marginal is uniform. A signed
    # density with n/4 negative signs achieves integral f² = integral f.
    cases = 0
    for n, power in ((32, 2), (96, 3)):
        a = [Q(1, power)]+[Q(1)]*(n-1)
        r = [Q(power**4)]+[Q(1, 16)]*(n-1)
        g = [a[i]**2*r[i] for i in range(n)]
        assert sum(r) <= n
        assert sum(x*x for x in g) <= n
        assert sum(x**-4 for x in a) <= 2*n
        for shift in (0, 1, n//2, n-1):
            for signpos in (0, n//4, n//2):
                f = [Q(-1 if (i-signpos) % n < n//4 else 1, 2)
                     for i in range(n)]
                assert sum(x*x for x in f) == sum(f) == n//4
                for k in (1, 2, 3, 4):
                    w = [Q((i*7+5) % 11-5, 5) for i in range(n)]
                    z = sum(x*y for x, y in zip(f, w))/n
                    inv = sum(abs(f[i])/(a[i]*a[(i+shift) % n]) for i in range(n))/n
                    energy = sum(abs(f[i])*a[i]*a[(i+shift) % n]*w[i]**(2*k)
                                 for i in range(n))/n
                    assert inv**2 <= 2
                    assert energy**2 * 2**k >= z**(4*k)
                    cases += 1
    # Under the sole mass bound, power 1/4 is the only one tested
    # simultaneously preserving inverse-fourth and direct-second norms.
    for scale in (2, 3, 7, 11):
        weight = Q(1, scale**8)
        works = []
        for p in range(5):
            a = Q(1, scale**p)
            g = a*a/weight
            if weight*g*g <= 1 and 1-weight+weight*a**-4 <= 2:
                works.append(p)
        assert works == [2]
    print(f"Signed weights: {cases} tests and 4 power obstructions")


def diameters():
    pairs = opposite = 0
    # Choose diameter cuts as in the pair derivative. Include projected
    # coincidences, wrap around the cut, and the two possible lifts.
    for length in (264, 280, 512):
        half = length//2
        scale = 8
        for start in range(0, length, 5):
            for delta, flip in product(range(scale+1), (0, half)):
                y = (start+delta+flip) % length
                cuts = [(start-1) % length, (start+delta+1) % length]
                others = [(start+delta+scale+1+t) % length
                          for t in (0, 14, half)]
                points = [start, y]+others
                rows = [{j for j, x in enumerate(points) if (x-c) % length < half}
                        for c in cuts]
                assert rows[0] ^ rows[1] == {0, 1}
                assert (1 in rows[0]) == (flip == 0)
                assert (0 in rows[0]) and (0 not in rows[1])
                pairs += 1
                opposite += int(flip != 0)
    assert opposite*2 == pairs

    # The commuting binomial identity at finite translation frequencies.
    identities = 0
    for s in range(1, 9):
        for u, v in product(range(1, 7), repeat=2):
            m = 2*s-1
            left = (Q(u, v)-1)**m
            right = sum(comb(m, j)*(u-1)**j*(1-v)**(m-j)
                        for j in range(m+1)) * Q(1, v**m)
            assert left == right
            assert min(max(j, m-j) for j in range(m+1)) == s
            identities += 1
    print(f"Diameters: {pairs} isolated pairs, {opposite} opposite,"
          f" {identities} binomial identities")


def shifted_counts():
    # One-coordinate configurations on an even circle, all original
    # graph components of size two and meeting both lists.
    length = 128
    half = length//2
    s = 2
    x = [0, 11, 23, 36]

    def dist(a, b):
        return min((a-b) % half, (b-a) % half)

    assert all(dist(a, b) > 2*s for a, b in combinations(x, 2))
    tests = 0
    candidates = set(range(length))
    for offsets in product(range(-s, s+1), repeat=4):
        y = [x[i]+offsets[i]+(i % 2)*half for i in range(4)]
        assert all(dist(a, b) > s for a, b in combinations(y, 2))
        shifts = {z for z in candidates if any(dist(x[0]+z, u) <= s for u in y)}
        assert len(shifts) <= 2*(2*s+1)*len(y)
        simultaneous = {z for z in candidates
                        if all(any(dist(a+z, b) <= s for b in y) for a in x)}
        assert 0 in simultaneous and simultaneous <= shifts
        tests += 1
    print(f"Shift projections: {tests} configurations on {length} mesh points")


def product_kernel():
    # Exact complex values on a four-cycle, represented by Gaussian
    # integer pairs. The factors 1/n in the DFT are suppressed on both
    # sides. Compare the sum over equal tuple totals with position space.
    phases = ((1, 0), (0, 1), (-1, 0), (0, -1))

    def mul(z, w):
        a, b = z
        c, d = w
        return (a*c-b*d, a*d+b*c)

    def add(values):
        z = list(values)
        return (sum(a for a, b in z), sum(b for a, b in z))

    def sq(z):
        return z[0]**2+z[1]**2

    def modes(row):
        return {p: add(mul((v, 0), phases[(-j*p) % 4]) for j, v in enumerate(row))
                for p in (1, 2, 3)}

    rows = [modes(x) for x in product((-1, 1), repeat=4)]
    tests = 0
    for x, y in product(rows, repeat=2):
        a = {p: mul((u, -v), y[p]) for p, (u, v) in x.items()}
        spatial = [add(mul(w, phases[p*z % 4]) for p, w in a.items())
                   for z in range(4)]
        for k in (1, 2, 3, 4):
            sums = [[] for _ in range(4)]
            for t in product(a, repeat=k):
                w = (1, 0)
                for p in t:
                    w = mul(w, a[p])
                sums[sum(t) % 4].append(w)
            kernel = sum(sq(add(u)) for u in sums)
            assert 4*kernel == sum(sq(w)**k for w in spatial)
            assert sq(spatial[0])**k <= sum(bool(u) for u in sums)*kernel
            tests += 1

    # No-wrapping, nonresonant deletion example in the symmetry section.
    # All momentum slots are collinear with (1,1,1).
    a = {1: -1, 2: 1, 3: 1, 4: 1}
    full = kept = count = 0
    for t in product(a, repeat=4):
        if sum(t[:2]) == sum(t[2:]):
            weight = prod(a[p] for p in t)
            full += weight
            if len(set(t)) == len(t):
                kept += weight
                count += 1
    assert (full, kept, count) == (20, -8, 8)
    print(f"Product kernels: {tests} Parseval identities and deletion {full} to {kept}")


def finite_counts():
    # Frequency-index count under ordinary addition without wrapping.
    # With k=2, one independent scalar relation for every resonant pair.
    cases = 0
    for width in range(1, 50):
        counts = Counter(a+b for a, b in product(range(width), repeat=2))
        total = sum(v*v for v in counts.values())
        assert total == (2*width**3+width)//3
        assert total*len(counts) >= width**4
        deleted = 0
        for a, b, c in product(range(width), repeat=3):
            d = a+b-c
            if 0 <= d < width and len({a, b, c, d}) < 4:
                deleted += 1
        assert deleted <= 6*width**2
        cases += 1

    # The positive matrix in Section 6 with B=2 log 2, L integral.
    # Multiplicity 4^L and Gibbs weight of each excited level 2^{-L}.
    prior = Q(1)
    for length in range(1, 13):
        count = 4**length
        z = 1+Q(count, 2**length)
        assert z == 1+2**length
        assert 1/z < prior
        prior = 1/z
    print(f"Counts: {cases} scalar sums and 12 fixed-cutoff matrices")


if __name__ == "__main__":
    signed_weights()
    diameters()
    shifted_counts()
    product_kernel()
    finite_counts()
