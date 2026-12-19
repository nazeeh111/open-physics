#!/usr/bin/env python3
"""Finite checks for Boundary profiles and transmission across Wilson shells.

Use Python 3.11+ with the standard library only. Rational Walsh matrices,
a fourth-root cubature and the loss accounting are exact. A separate
enumeration uses 65-digit Decimal arithmetic on an open critical Ising
strip. It checks finite local identities, with no claim about a continuum
limit, an infinite-volume exponent or a Wilson threshold.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from itertools import product


def character(i, x):
    return -1 if (i & x).bit_count() % 2 else 1


def kernel(q, indices):
    """A 32-state probability kernel with the indicated Walsh coefficients."""
    weights = [sum(character(i, t) * a for i, a in indices) for t in range(32)]
    row = [q * (1 + t) for t in weights]
    assert min(row) > 0 and sum(row) == 1
    return row


def fourier(row):
    return [sum(w * character(i, x) for x, w in enumerate(row))
            for i in range(len(row))]


def compose(first, second):
    return [sum(first[x] * second[x ^ y] for x in range(32)) for y in range(32)]


def profile():
    q = Q(1, 32)
    for j in range(1, 7):
        a = Q(1, 3**j)
        coeff = [(i, a**4) for i in range(1, 22)]
        row = kernel(q, coeff + [(22, a**5)])
        main = kernel(q, coeff)
        assert sum(abs(x-y) for x, y in zip(row, main)) == a**5
        assert fourier(row)[1:22] == [a**4] * 21
        gram = fourier(compose(row, row))
        assert gram[1:22] == [a**8] * 21 and gram[22] == a**10
        assert gram[23:] == [0] * 9
        for s in range(32):
            residual = [row[x ^ s] - main[x ^ s] for x in range(32)]
            assert sum(map(abs, residual)) == a**5
            for i in range(1, 22):
                estimate = sum(row[x ^ s] * character(i, x)
                               for x in range(32)) / a**4
                assert estimate == character(i, s)
    print("Walsh laws: 192 conditional rows, 21 exact profiles, fifth-power residual")


def rank_products():
    q = Q(1, 32)
    first = kernel(q, [(i, Q(1, 16)) for i in range(1, 10)])
    disjoint = kernel(q, [(i, Q(1, 16)) for i in range(10, 19)])
    eight = kernel(q, [(i, Q(1, 16)) for i in range(2, 11)])
    assert fourier(compose(first, disjoint)) == [1] + [0] * 31
    assert sum(v > 0 for v in fourier(compose(first, eight))[1:]) == 8
    row = first
    for lag in range(1, 43):
        spectrum = sorted(fourier(row)[1:], reverse=True)
        assert spectrum[8] * (2**lag)**4 == 1 and spectrum[9] == 0
        c = spectrum[8]**2
        assert c * (2**lag)**8 == 1
        assert c / 256 / (c + Q(1, 2**(10*lag))) == Q(1, 256) / (1 + Q(1, 4**lag))
        row = compose(row, first)
    print("Rank-nine products: 42 critical delays and losses of one or nine directions")


def dft_cube():
    # Exact cubature of the Fourier Gram for a 4-by-4-by-4 array.
    sites = list(product(range(4), repeat=3))
    phases = [[sum(x*y for x, y in zip(b, p)) % 4 for p in sites] for b in sites]
    for i, f in enumerate(phases):
        for j, g in enumerate(phases):
            counts = [0, 0, 0, 0]
            for p, q in zip(f, g):
                counts[(p-q) % 4] += 1
            assert counts[0]-counts[2] == (64 if i == j else 0)
            assert counts[1] == counts[3]
    print("Momentum cube: all 4096 entries of an orthogonal Gram by exact cubature")


def losses():
    # Diagonal examples permit every ordering of the local principal axes.
    # The costs are binary logarithms of squared singular values.
    for seed in range(96):
        d, n, step = 27, 78, 5
        a = [0] * d
        bad = total = 0
        for i in range(n):
            b = [v + ((j*j + i*seed + j*i + seed) % 9 if (i + seed) % 17 == 0
                      else int((j*seed + i + j) % 8 == 0))
                 for j, v in enumerate(a)]
            delta = sum(b) - sum(a)
            total += delta
            if delta > d:
                bad += 1
            else:
                assert sum(y-x <= 2 for x, y in zip(a, b)) >= (d+1)//2
            a = b
        assert total == sum(a) and bad*d <= total
        assert step * n >= max(a)
    print("Dimension loss: 7488 increments and 96 telescoped determinants")


def posterior():
    getcontext().prec = 65
    precision = D("1e-48")
    E = 1 + D(2).sqrt()                     # exp(2J_c)
    odds = D(2000)                          # exp(2h)
    q = E**4 / odds
    assert 4*q < 1
    edges = [(i, i+1) for i in range(8) if i % 4 != 3]
    edges += [(i, i+4) for i in range(4)]
    spin = lambda x, i: (x >> i) & 1
    weights = [E**sum(spin(x, i) == spin(x, j) for i, j in edges) for x in range(256)]

    def matrix(y, mask):
        mat = [[D(0), D(0)], [D(0), D(0)]]
        for x, w in enumerate(weights):
            mat[x & 1][x >> 7] += w / odds**(((y ^ x) & mask).bit_count())
        return mat

    # The buffer contains the six other sites, including all neighbors.
    # Sites 0 and 7 are at graph distance 4, at maximum distance 3.
    change = D(0)
    collar = D(0)
    for interior in range(64):
        data = interior << 1
        a = matrix(data, 126)
        unconditioned = [sum(row) for row in a]
        for exterior in (0, 1):
            b = matrix(data | exterior << 7, 254)
            conditioned = [sum(row) for row in b]
            ratio = (unconditioned[0]*conditioned[1])/(conditioned[0]*unconditioned[1])
            collar = max(collar, abs(ratio.ln()))
        for boundary in (0, 1, 128, 129):
            a = matrix(data | boundary, 255)
            p = a[1][0] / (a[1][0] + a[0][0])
            q1 = a[1][1] / (a[1][1] + a[0][1])
            change = max(change, abs(p-q1))
            # Exact local odds with neighbors held at their observed values
            # would generally be wrong. Use the hidden-spin conditional law.
            for b in (0, 1):
                val = D(0)
                for x in range(b << 7, (b+1) << 7, 2):
                    neighbors = 2*(spin(x, 1)+spin(x, 4))-2
                    w = weights[x] / odds**(((data | boundary) ^ x).bit_count())
                    val += w * E**neighbors
                correction = odds**(2*(boundary & 1)-1)
                assert abs(val * correction / a[1][b] - 1) < precision
    assert D(0) < change < (4*q)**4
    assert D(0) < collar < 8 * E**4 * (4*q)**3
    print("Ising strip: 256 complete observation masks, 512 odds identities")
    print(f"Max posterior influence {change:.7E}, bound {(4*q)**4:.7E}")
    print(f"Max log-odds change across observed collar {collar:.7E}")


if __name__ == "__main__":
    profile()
    rank_products()
    dft_cube()
    losses()
    posterior()
