#!/usr/bin/env python3
"""Exact controls for center-fluctuation.tex using the standard library.

These test finite algebra, Fourier normalizations and geometric choices.
No trajectory in Yang--Mills theory is numerically inferred.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial


def components(n, links):
    comp = [{i} for i in range(n)]
    for a, b in links:
        left = next(x for x in comp if a in x)
        right = next(x for x in comp if b in x)
        if left != right:
            left.update(right)
            comp.remove(right)
    return comp


def geometry():
    # All possible coordinate graphs with at most six translated marks.
    graphs = 0
    admissible = 0
    for n in (2, 4, 6):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            links = [edge for i, edge in enumerate(edges) if (mask >> i) & 1]
            c = components(n, links)
            if all(len(x) > 1 for x in c):
                admissible += 1
                assert 2*len(c) <= n
            graphs += 1

    # Opposite-cut Cauchy test in half-step units, including odd periods.
    # The previously tempting unsplit estimate has normalized squared
    # sums Z(N+r1-r2) and Z(N+r2-r1) with product larger than Z(N)^2.
    periods = 0
    z = lambda n: Q(1)+Q(2, 3)**n
    assert z(9)*z(15) > z(12)**2
    for n in range(22, 38):
        for r1, r2 in product(range(1, 6), repeat=2):
            for cut in (0, 1):
                a1 = 6+cut
                b1 = n-2*r1-a1
                a2 = 4+cut
                b2 = n-2*r2-a2
                assert (a1+a2) % 2 == (b1+b2) % 2 == 0
                for shift in (-2, 0, 2):
                    assert min(a1+2*shift, b1-2*shift, a2, b2) > 0
                    assert 2*r1+(a1+2*shift)+(b1-2*shift) == n
                    assert 2*r2+a2+b2 == n
                    periods += 1

    # Exact geometric tests in units of S/128. Cover both orientations,
    # the antipode itself, adversarial locations on candidate cuts and
    # transition endpoints of the smooth half-circle indicators.
    unit = 128
    length = 8*unit

    def dist(y, cut):
        return min((y-cut) % (length//2), (cut-y) % (length//2))

    def half(y, cut):
        return (y-cut) % length < length//2

    tested = 0
    for sign in (-1, 1):
        cuts = [sign*j*8 for j in range(1, 8)]
        samples = [0, length//2, unit, length-unit]
        samples += [(t+x+delta) % length for t in cuts
                    for x in (0, length//2) for delta in (-2, -1, 0, 1, 2)]
        for r in (sign*unit, sign*235, sign*(length//2)):
            for z, u in product(samples, repeat=2):
                x = (0, r, z, u)
                good = [c for c in cuts if min(dist(y, c) for y in x) >= 2]
                assert len(good) >= 5
                for c in good:
                    active = [i for i in range(4) if half(x[i], c) == half(r, c)]
                    assert 0 not in active and 1 in active
                    assert sum((-3, 3, 5, -5)[i] for i in active) in (3, 8, -2)
                tested += 1

    # An isolated point modulo the half-period enters one of the two
    # translated halves. The other labels are identical in those halves.
    # Arbitrary frequency sums (including vanishing subset sums) are legal.
    singleton = 0
    for x in product(range(0, length, 64), repeat=3):
        if min(dist(y, 0) for y in x) < unit:
            continue
        labels = (0,)+x
        rows = [{i for i, y in enumerate(labels) if half(y, c)} for c in (-32, 32)]
        assert rows[0] ^ rows[1] == {0}
        for freq in ((3, -3, -3, 3), (3, 4, -5, -2), (3, -3, 7, 4)):
            sums = [sum(freq[i] for i in row) for row in rows]
            assert abs(sums[0]-sums[1]) == 3 and any(t % 8 for t in sums)
        singleton += 1
    print(f"Exact geometry: {graphs} graphs, {admissible} with no singleton,"
          f" {periods} exact periods, {tested} four-position cuts,"
          f" {singleton} isolated configurations")


def fourth_moment():
    # Independent real signs. Frequencies n/4 are fourth roots of unity,
    # so the two coordinates of the Fourier sum are integral.
    probes = 0
    for n in (4, 8, 12):
        moments = [0]*4
        for row in product((-1, 1), repeat=n):
            re = sum(row[::4])-sum(row[2::4])
            im = sum(row[1::4])-sum(row[3::4])
            for k in range(1, 5):
                moments[k-1] += (re*re+im*im)**k
        for k, total in enumerate(moments, 1):
            normalized = Q(total, 2**n*n**(2*k))
            assert normalized <= Q(factorial(2*k), n**k)
            if k == 1:
                assert normalized == Q(1, n)
            probes += 1
        # Exact nonergodic counterexample with hidden sign sigma.
        # The pair F, sigma*F has A_0=sigma and nonvanishing variance.
        assert Q(1, 2)*(1**2+(-1)**2) == 1
        assert Q(sum(row[i]**2 for i in range(n)), n) == 1
    print(f"Exact even moments: {probes} expectations up to order eight")


def char(p, x):
    return (-1)**bin(p & x).count("1")


def insertion(eigs, values, first, last):
    """Four-state torus Z2 x Z2, character basis, P^first diag(f) P^last."""
    coeff = [Q(sum(char(p, x)*values[x] for x in range(4)), 4) for p in range(4)]
    return [[eigs[b]**first*coeff[a ^ b]*eigs[a]**last for a in range(4)]
            for b in range(4)]


def transition_test():
    # Unequal temporal slabs, signed restrictions, and sums over a coarse
    # subgroup. Identities are computed with normalized rational weights.
    eigs = [Q(1), Q(99, 100), Q(1, 3), Q(33, 100)]
    assert all(sum(eigs[p]*char(p, x) for p in range(4)) > 0 for x in range(4))
    n = 24
    z = sum(t**n for t in eigs)
    marks = list(product((-1, 1), repeat=4))
    words = [insertion(eigs, x, 1, 1) for x in marks]
    others = [insertion(eigs, x, 1, 2) for x in marks]
    cases = mixed = strict = 0
    for length in (0, 1, 2, 4, 6):
        span = 2+3+length
        assert 2*span < n
        for r in (1, 2, 4):
            mass = sum(t**n for t in eigs[:r])
            prob = mass/z
            for i, j in product(range(len(words)), range(len(others))):
                a, b = words[i], others[j]
                signed = [Q(0)]*4
                clipped = [Q(0)]*4
                for left, right in product(range(r), range(4)):
                    x, y = eigs[left], eigs[right]
                    t = a[right][left]*b[right][left]*x**(n-2-3)/mass
                    signed[left ^ right] += t*(y/x)**length
                    clipped[left ^ right] += t*min(Q(1), y/x)**length
                dist = sum(map(abs, (x-y for x, y in zip(signed, clipped))))
                assert dist*prob <= Q(length, n-span)
                strict += int(dist > 0)
                pure = [a[p][0]*b[p][0]*eigs[p]**length for p in range(4)]
                delta = sum(abs(x-y) for x, y in zip(signed, pure))
                assert delta <= 2*((1/eigs[r-1])**span-1)
                if r == 1:
                    assert delta == 0
                errors = [x-y for x, y in zip(signed, clipped)]
                assert sum(abs(errors[p]+errors[p+2]) for p in range(2)) <= dist
                assert abs(sum(signed))**2*prob <= 1
                cases += 1
                mixed += int(i != j)
    assert strict > 0
    print(f"Exact clipped transitions: {cases} comparisons, {mixed} unequal marks,"
          f" {strict} nonzero clipping corrections")


def heating_check():
    # Ground and 2^L identical states of energy log 2. The thermal
    # probability below any small positive threshold equals 1/2.
    for L in (1, 2, 4, 8, 16, 32, 64, 128):
        z = 1+2**L*Q(1, 2**L)
        later = 1+2**L*Q(1, 2**(L+1))
        assert 1/z == Q(1, 2)
        assert later/z == Q(3, 4)
    print("Exact lower-tail test: 8 multiplicities and forward ratios below one")


if __name__ == "__main__":
    geometry()
    fourth_moment()
    transition_test()
    heating_check()
