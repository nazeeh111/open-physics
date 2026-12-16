#!/usr/bin/env python3
"""Small exact checks for Mesoscopic plaquette correlations in Wilson theory.

Only the Python standard library is used. These tests check identities and
finite examples. They cannot test the quantitative entropy or continuum limits.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, prod


def step(x, i):
    return tuple(v + int(k == i) for k, v in enumerate(x))


def check_rank(lengths):
    # Incidence modulo 2 gives a certified lower bound on the real curl rank.
    sites = list(product(*(range(n) for n in lengths)))
    edges = [(x, i) for x in sites for i in range(4) if x[i] + 1 < lengths[i]]
    bits = {e: 1 << j for j, e in enumerate(edges)}
    pivots = {}
    faces = 0
    for x in sites:
        for i, j in combinations(range(4), 2):
            if (x, i) not in bits or (x, j) not in bits:
                continue
            faces += 1
            row = bits[x, i] ^ bits[step(x, i), j] ^ bits[step(x, j), i] ^ bits[x, j]
            while row:
                h = row.bit_length()
                if h not in pivots:
                    pivots[h] = row
                    break
                row ^= pivots[h]
    assert len(pivots) == len(edges) - len(sites) + 1
    remainder = F(len(pivots)) - F(faces, 2)
    assert 0 <= remainder <= sum(prod(lengths) // n for n in lengths)
    return len(pivots)


def check_symbol():
    # Real Fourier coefficients of the 12,12 projection on the 4^4 torus.
    q = (0, 2, 4, 2)
    cs = (1, 0, -1, 0)
    coeff = [F() for _ in range(4)]
    noise = [F() for _ in range(4)]
    for p in product(range(4), repeat=4):
        num, den = q[p[0]] + q[p[1]], sum(q[k] for k in p)
        if not den:
            continue
        for h in range(4):
            shift = cs[h * p[2] % 4]
            coeff[h] += F(shift * num, 256 * den)
            noise[h] += F(shift * num, 256)
    assert coeff[0] == F(255, 512)
    assert coeff[1] == coeff[3] and coeff[1] > coeff[2] > 0
    assert noise == [4, 0, 0, 0]
    return tuple(str(v) for v in coeff)


def check_frame_cancellation():
    def a(x, i):
        return (17 * x[0] * x[1] + 3 * x[2] ** 2 + x[3] - 5 * i) % 37

    def f(y, offset):
        return (sum((3 * k + 1) * v for k, v in enumerate(y + offset)) ** 2) % 17

    def curl(field, x):
        return field(x, 0) + field(step(x, 0), 1) - field(step(x, 1), 0) - field(x, 1)

    tests = 0
    for L in (3, 5, 7):
        for x in product((-2, 0, 3), repeat=4):
            def coarse(y, i):
                path = [tuple(L * v + x[k] + s * int(i == k)
                              for k, v in enumerate(y)) for s in range(L)]
                return f(y, x) - f(step(y, i), x) + sum(a(z, i) for z in path)

            total = sum(curl(a, (x[0] + i, x[1] + j, x[2], x[3]))
                        for i in range(L) for j in range(L))
            assert curl(coarse, (0, 0, 0, 0)) == total
            tests += 1
    return tests


def check_averages():
    tests = 0
    for L in (3, 5, 7):
        coeff = Counter({0: 1})
        for J in range(1, 33):
            nxt = Counter()
            for i, c in coeff.items():
                for j in range(L):
                    nxt[i + j] += c
            if J >= 5:
                mass = L ** (J - 1)
                assert sum(coeff.values()) == mass
                # A plaquette uses an unnormalized L-fold sum in two axes.
                norm = F(sum(c * c for c in coeff.values()) *
                         sum(c * c for c in nxt.values()), mass ** 4)
                assert 0 < (J - 1) * norm <= 2
                tests += 1
            coeff = nxt
    return tests


def check_constants():
    log13_lower = 2 * sum(F(6, 7) ** (2 * j + 1) / (2 * j + 1)
                          for j in range(12))
    assert log13_lower > F(51, 20)
    assert F(51, 20) ** 2 > F(13, 2)
    # Check exponent margins in the Taylor and two-point estimates.
    q, h, block = F(1, 100), F(1, 3000), F(1, 2000)
    link = 2 * q - F(3, 8)
    assert 1 + 4 * q + 3 * link == -F(1, 40)
    assert F(1, 2) + 10 * block + 2 * link <= -F(1, 5)
    assert h + block < F(1, 1000)
    assert 8 * h + 2 * (h + block) - q / 2 == -F(1, 1500)
    # Character separation for one example with D=2, T=2 and 1/2 <= u <= 4.
    # Replacing e by 3 bounds the noise from above and the bare term from below.
    k = 128
    upper = F(3 ** 2 * 2 ** k, factorial(k)) ** 4
    lower = F(1, 3 ** 4 * 4 ** k * factorial(k) * 8 ** k)
    assert upper < lower


if __name__ == "__main__":
    ranks = [check_rank(s) for s in ((2,) * 4, (2, 3, 2, 3), (3,) * 4)]
    print("Free curl ranks", ranks)
    print("Four periodic Fourier coefficients", check_symbol())
    print("Frame and Stokes identities", check_frame_cancellation())
    print("Block weight norms", check_averages())
    check_constants()
    print("Exponent margins and sample character bounds passed.")

