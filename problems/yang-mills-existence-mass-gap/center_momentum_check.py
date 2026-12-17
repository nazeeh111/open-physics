#!/usr/bin/env python3
"""Finite controls for center-momentum.tex.

Counts, transfer signs, split monomials and discrete Fourier normalizations
use exact integer or rational arithmetic. The last grid experiment is a
floating-point diagnostic of the nonlocal example, not lattice gauge data.
"""

from fractions import Fraction
from itertools import product
from math import cos, isqrt, pi, sin, sqrt
from random import Random


def above(a, norm, threshold):
    """Inertia at a rational threshold by fraction-free symmetric elimination.

    All leading pivots are nonzero since the scaled threshold is a nonintegral
    rational number and all principal blocks have monic integral polynomials.
    """
    p, q = threshold.numerator, threshold.denominator
    assert p*norm % q
    b = [[q*x - p*norm*int(i == j) for j, x in enumerate(row)]
         for i, row in enumerate(a)]
    n = len(b)
    piv = 1
    count = 0
    for k in range(n):
        nxt = b[k][k]
        assert nxt
        count += int(nxt*piv > 0)
        for i in range(k+1, n):
            for j in range(k+1, n):
                t = nxt*b[i][j] - b[i][k]*b[k][j]
                assert t % piv == 0
                b[i][j] = t//piv
        piv = nxt
    return count


def signed_pair(n, rng):
    """A two-sheet Markov lift with even and odd blocks A and S."""
    norm = 32*n
    a = [[0]*n for _ in range(n)]
    s = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i):
            t = rng.randint(2, 14)
            a[i][j] = a[j][i] = t
            s[i][j] = s[j][i] = (t-1)*rng.choice((-1, 1))
    for i in range(n):
        a[i][i] = norm-sum(a[i])
        s[i][i] = a[i][i]-rng.randint(1, n)
    return a, s, norm


def rank_tests():
    rng = Random(900173)
    models = cases = same_threshold_fails = bare_count_fails = 0
    thresholds = [Fraction(j, 127) for j in range(42, 127, 3)]
    for n in range(3, 12):
        for _ in range(12):
            a, s, norm = signed_pair(n, rng)
            assert all(sum(row) == norm for row in a)
            assert all(x > abs(y) for u, v in zip(a, s) for x, y in zip(u, v))
            for block in [a, s]:
                assert all(2*row[i] > sum(map(abs, row)) for i, row in enumerate(block))
            models += 1
            even = {x: above(a, norm, x) for x in thresholds}
            odd = {x: above(s, norm, x) for x in thresholds}
            for x in thresholds:
                same_threshold_fails += int(odd[x] > even[x])
                for y in thresholds:
                    if y*y <= x:
                        continue
                    cases += 1
                    assert odd[y]*(y*y-x) <= even[x]*(1-x)
                    assert even[y]*(y*y-x) <= even[x]*(1-x)
                    bare_count_fails += int(odd[y] > even[x])
    assert same_threshold_fails > 0
    print(f"Exact ranks: {models} strictly positive Markov lifts, {cases} threshold pairs,"
          f" {same_threshold_fails} failures of direct same-threshold comparison")
    # Positive two-sheet examples with x<y² but odd(y)>even(x).
    # On six points a lazy cycle has on-axis even eigenvalues 1,1/4,1/4,
    # and odd ones 3/4,3/4,0. Give Q weight 9/10 and I and J weight 1/20.
    # Freeze K copies mixed by a second positive kernel. All rational.
    for k in (1, 2, 3, 8, 20):
        x, y = Fraction(1, 3), Fraction(2, 3)
        even_spectrum = [Fraction(1), Fraction(11, 40), Fraction(11, 40)]
        odd_spectrum = [Fraction(29, 40), Fraction(29, 40), Fraction(1, 20)]
        other = [Fraction(1)] + [Fraction(19, 20)]*(k-1)
        a = sum(v*w > x for v, w in product(even_spectrum, other))
        b = sum(v*w > y for v, w in product(odd_spectrum, other))
        assert x < y*y and a == k and b == 2*k and b*(y*y-x) <= a*(1-x)
        bare_count_fails += 1
    assert bare_count_fails >= 5
    print(f"Exact countertests: {bare_count_fails} cases with odd(y)>even(x) for y^2>x")


def split_tests():
    n = 0
    for s in range(1, 7):
        for l in range(2*s, 2*s+8):
            for h, g in [(4*l, 4*l), (4*l+1, 9*l), (9*l, 4*l+3)]:
                for x, y in product((0, 1, 2, 3, 7, 11, 13), repeat=2):
                    # Binomial finite differences, independent of the simplified formula.
                    diff = [x**(h+j)*y**(g-j) for j in range(s+1)]
                    for _ in range(s):
                        diff = [v-u for u, v in zip(diff, diff[1:])]
                    z = diff[0]
                    assert z == (x-y)**s*x**h*y**(g-s)
                    dom = x**(h+l)*y**(g-l) if x >= y else x**(h-l)*y**(g+l)
                    assert abs(z)*l**s <= s**s*dom
                    factor = 5
                    assert (factor*x)**(h+l)*(factor*y)**(g-l) == (
                        factor**(h+g)*x**(h+l)*y**(g-l))
                    n += 1
    print(f"Exact spatial cuts: {n} signed monomial differences, both orientations and zero modes")


def fourth_roots_grid():
    # Integer Gaussian units for Z_4^3 and a=1/2, L=2.
    axes = list(product(range(4), repeat=3))
    zeta = ((1, 0), (0, 1), (-1, 0), (0, -1))
    tested = 0
    for p, q in product(axes, repeat=2):
        phase = tuple(y-x for x, y in zip(p, q))
        terms = [zeta[sum(i*j for i, j in zip(phase, a)) % 4] for a in axes]
        re, im = map(sum, zip(*terms))
        assert im == 0
        assert Fraction(re, 8) == 8*int(p == q)
        tested += 1
    print(f"Exact discrete Fourier projections: {tested} pairs, spatial factor L^3")


def transpose(a):
    return [list(row) for row in zip(*a)]


def matmul(a, b):
    return [[sum(x*y for x, y in zip(u, v)) for v in transpose(b)] for u in a]


def inner(a, b):
    return sum(x*y for u, v in zip(a, b) for x, y in zip(u, v))


def householder(u):
    norm = sum(x*x for x in u)
    return [[Fraction(int(i == j))-Fraction(2*x*y, norm) for j, y in enumerate(u)]
            for i, x in enumerate(u)]


def symmetry_test():
    # Rectangular singular systems built from exact Householder matrices.
    # V = U diag(s,t) W^t, left and right absolute values constructed
    # independently of each other.
    matrices = []
    for i in range(1, 9):
        u = householder((i, 1-i, 2))
        w = householder((i+1, 1))
        q = matmul([row[:2] for row in u], transpose(w))
        for s, t in ((1, 2), (3, 0), (0, 0), (2, 2)):
            v = matmul(matmul(u, [[s, 0], [0, t], [0, 0]]), transpose(w))
            b = matmul(matmul(u, [[s, 0, 0], [0, t, 0], [0, 0, 0]]), transpose(u))
            c = matmul(matmul(w, [[s, 0], [0, t]]), transpose(w))
            assert matmul(v, transpose(v)) == matmul(b, b)
            assert matmul(transpose(v), v) == matmul(c, c)
            assert matmul(v, transpose(q)) == b
            matrices.append((v, b, c))
    strict = 0
    for a, b, c in matrices:
        for x, y, z in matrices:
            lhs = inner(a, x)**2
            rhs = inner(b, y)*inner(c, z)
            assert lhs <= rhs
            strict += int(lhs < rhs)
    # In the regular finite group a normalized point basis and its orbit
    # give V = sqrt(d) times a permutation matrix. B = sqrt(d) I, so
    # its vacuum overlaps have total square d^2. Use square d for integers.
    for root in (1, 2, 3, 4):
        d = root**2
        b = [[root*int(i == j) for j in range(d)] for i in range(d)]
        for x in range(d):
            v = [[root*int(i == (x+j) % d) for j in range(d)] for i in range(d)]
            assert matmul(v, transpose(v)) == matmul(b, b)
        assert inner(b, b) == d*d
    print(f"Exact symmetry control: {len(matrices)**2} trace comparisons,"
          f" {strict} strict, 4 saturated Bessel bounds")


def folded_target(levels, l):
    points, used = [], set()
    for p, target in levels:
        size = sqrt(sum(t*t for t in p))
        r = round(sqrt(l*(target-size)/(2*pi*pi)))
        n = [l*round(p[0]*l/(2*pi))+r] + [round(t*l*l/(2*pi)) for t in p[1:]]
        while tuple(n) in used:
            n[1] += 1
        used.add(tuple(n))
        q = tuple(2*pi*t/(l*l) for t in n)
        energy = sqrt(sum((2*l*sin(t/(2*l)))**2 for t in q)) + l*(1-cos(2*pi*r/l))
        assert energy >= 0
        points.append((q, energy))
    assert len(used) == len(levels)
    return points


def long_jump_diagnostic():
    p = (1.25, 2.5, 0.75)
    e = sqrt(sum(t*t for t in p))
    levels = [(p, e+t) for t in (0, 0, 0.5, 1, 2, 2, 4, 4, 10)]
    levels += [((0., 0., 0.), 0.)]*3
    for l in (2**10, 2**15, 2**20, 2**25):
        approximants = folded_target(levels, l)
        errors = [abs(E-D)+sum(abs(t-u) for t, u in zip(p, q))
                  for (p, E), (q, D) in zip(levels, approximants)]
        assert max(errors) <= 45/isqrt(l)
    print(f"Floating-point diagnostic: {len(levels)} distinct lines, four lattices,"
          f" maximum final energy plus momentum error {max(errors):.6g}")


if __name__ == "__main__":
    rank_tests()
    split_tests()
    fourth_roots_grid()
    symmetry_test()
    long_jump_diagnostic()
