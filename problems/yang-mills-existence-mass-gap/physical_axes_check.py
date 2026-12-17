"""Rational calculation of the full 21 by 21 joint density polynomial.

The normalization throughout the script is pi times the density.
The differentiation below precedes restriction to the cone or an axis.
Only standard-library arithmetic is used.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod

coords = range(4)
faces = list(combinations(coords, 2))
basis = list(combinations_with_replacement(range(6), 2))
weight = [1 if i == j else 2 for i, j in basis]
phase = [int(0 in faces[i])+int(0 in faces[j]) for i, j in basis]
unit = (0, 0, 0, 0)
norm = 8*4**4*factorial(4)*factorial(5)


def power(*variables):
    return tuple(variables.count(i) for i in coords)


def add(a, b):
    return tuple(i+j for i, j in zip(a, b))


def diff(a, b):
    return tuple(i-j for i, j in zip(a, b))


def multiply(a, b):
    out = defaultdict(int)
    for i, c in a.items():
        for j, d in b.items():
            out[add(i, j)] += c*d
    return {k: v for k, v in out.items() if v}


def one_factor(r, s):
    # Row index r, column s. Start with a coordinate two-form at s.
    # Compute the contraction and then exterior multiplication by a linear variable.
    i, j = faces[r]
    k, l = faces[s]
    out = defaultdict(int)
    if r == s:
        for u in coords:
            out[power(u, u)] += 1
    for a, b, sign in ((i, j, 1), (j, i, -1)):
        if b == l:
            out[power(a, k)] -= 2*sign
        if b == k:
            out[power(a, l)] += 2*sign
    return {x: (-v if i == 0 else v) for x, v in out.items() if v}


symbol = [[one_factor(r, s) for s in range(6)] for r in range(6)]
base = {unit: 1}
for _ in range(4):
    base = multiply(base, {power(i, i): 1 if i == 0 else -1 for i in coords})


def entry(r, s):
    # Use ordinary entries of the symmetric matrix as coordinates.
    # The resulting matrix is self-adjoint for the diagonal metric 'weight'.
    i, j = basis[r]
    k, l = basis[s]
    poly = defaultdict(int)
    for a, b in sorted({(k, l), (l, k)}):
        for u, c in multiply(symbol[i][a], symbol[j][b]).items():
            poly[u] += c
    out = defaultdict(int)
    for op, coeff in poly.items():
        if not coeff:
            continue
        # Conjugate by a diagonal unitary so the result has real entries.
        exponent = (sum(op[1:])+phase[s]-phase[r]) % 4
        assert exponent in (0, 2)
        sign = 1 if exponent == 0 else -1
        for t, ct in base.items():
            z = diff(t, op)
            if min(z) < 0:
                continue
            mult = prod(factorial(v)//factorial(k) for v, k in zip(t, z))
            out[z] += sign*coeff*ct*mult
    return {z: F(x, norm) for z, x in out.items() if x}


I = range(21)
terms = [[entry(j, k) for k in I] for j in I]


def odd_df(n):
    return prod(range(n, 0, -2))


def unit_ball(z):
    # One over pi times the integral in the spatial unit ball at energy one.
    if any(j % 2 for j in z[1:]):
        return F(0)
    return F(4*prod(odd_df(j-1) for j in z[1:]), odd_df(sum(z[1:])+3))


def eval_at(E, x, y, z):
    def value(poly):
        return sum(c*E**i*x**j*y**k*z**l for (i, j, k, l), c in poly.items())
    return [[value(p) for p in row] for row in terms]


def pivots(A):
    # Positive congruence elimination, skipping null rows.
    T = [[weight[i]*A[i][j] for j in I] for i in I]
    rank = 0
    for k in I:
        assert T[k][k] >= 0
        if T[k][k] == 0:
            assert all(T[k][j] == 0 for j in range(k, 21))
            continue
        rank += 1
        for i in range(k+1, 21):
            for j in range(k+1, 21):
                T[i][j] -= T[i][k]*T[k][j]/T[k][k]
    return rank



def rest_blocks():
    # Check the block formulas in the ordered basis 01,02,03,23,31,12.
    # Remove the diagonal unitary used to compute real entries, including
    # the sign of face 31. Compare all columns, not just the kernel.
    order = [0, 1, 2, 5, 4, 3]
    signs = [1, 1, 1, 1, -1, 1]
    pairs = [basis.index(tuple(sorted((order[k], order[l])))) for k, l in basis]
    sig = [signs[k]*signs[l] for k, l in basis]
    source = eval_at(1, 0, 0, 0)
    for s in I:
        a0, b0 = basis[s]
        f = [[int(tuple(sorted((i, j))) == (a0, b0)) for j in range(6)] for i in range(6)]
        a = [v[:3] for v in f[:3]]
        c = [v[3:] for v in f[:3]]
        d = [v[3:] for v in f[3:]]
        tr = lambda m: sum(m[i][i] for i in range(3))
        def diag(A, D, j, k):
            return (7*A[j][k]+tr(A)*int(j == k)+5*(tr(D)*int(j == k)-D[j][k]))
        for r in I:
            j, k = basis[r]
            if k < 3:
                goal = diag(a, d, j, k)
            elif j >= 3:
                goal = diag(d, a, j-3, k-3)
            else:
                goal = c[j][k-3]+c[k-3][j]+6*tr(c)*int(j == k-3)
            i0, j0 = pairs[r], pairs[s]
            v = source[i0][j0]
            factor = (phase[i0]-phase[j0]) % 4
            assert not v or factor in (0, 2)
            if factor == 2:
                v = -v
            assert 2*15360*sig[s]*sig[r]*v == goal
    print("Electric and magnetic rest formulas: all 441 entries agree.")


def main():
    rest_blocks()
    assert len(basis) == 21
    for i, j in product(I, repeat=2):
        p = terms[i][j]
        assert all(sum(z) == 4 for z in p)
        assert {z: weight[i]*x for z, x in p.items()} == {
            z: weight[j]*x for z, x in terms[j][i].items()}
        assert sum(x*unit_ball(z) for z, x in p.items()) == F(i == j, factorial(7))
    print("All 441 entries: degree four, Hermitian metric, exact energy marginal.")
    for v in ((1, 0, 0, 0), (2, 1, 0, 0), (7, 3, 4, 2)):
        q = eval_at(*v)
        assert pivots(q) == 17
        print("Interior sample", v, "rank", pivots(q), "trace times pi", sum(q[i][i] for i in I))
    for v in ((1, 1, 0, 0), (3, 1, -2, 2), (5, 0, 4, -3)):
        q = eval_at(*v)
        lam = F(v[0]**4, 960)
        assert pivots(q) == 3
        assert sum(q[i][i] for i in I) == 3*lam
        for i, j in product(I, repeat=2):
            assert sum(q[i][k]*q[k][j] for k in I) == lam*q[i][j]
    print("Three null directions: rank three, one-sided positive eigenvalue times pi = E^4/960.")
    assert 4*F(3, 960)/7 == F(1, 560)
    # Traces after radial integration. Derive the thin strip derivative
    # independently from the integrated polynomial on a truncated ball.
    deriv = sum(c*unit_ball(z)*(sum(z[1:])+3) for i in I for z, c in terms[i][i].items())
    assert deriv/7 == F(1, 560)
    print("Integrated radial polynomial gives the strip coefficient", deriv/7)


if __name__ == "__main__":
    main()
