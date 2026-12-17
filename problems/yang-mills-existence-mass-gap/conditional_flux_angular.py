"""Independent arithmetic checks of the two endpoint calculations.

This uses a finite rotation group and exact rational matrices. No link law
or asymptotic physical statement is inferred by the program.
"""
from fractions import Fraction as F
from itertools import permutations, product, combinations_with_replacement


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def mul(a, b):
    bt = list(zip(*b))
    return [[dot(row, col) for col in bt] for row in a]


def transpose(a):
    return [list(row) for row in zip(*a)]


def inverse(a):
    n = len(a)
    rows = [[F(x) for x in row]+[F(i == j) for j in range(n)] for i, row in enumerate(a)]
    for i in range(n):
        k = next(j for j in range(i, n) if rows[j][i])
        rows[k], rows[i] = rows[i], rows[k]
        pivot = rows[i][i]
        rows[i] = [v/pivot for v in rows[i]]
        for j in range(n):
            if j != i:
                r = rows[j][i]
                rows[j] = [x-r*y for x, y in zip(rows[j], rows[i])]
    return [r[n:] for r in rows]


def projected_dimension():
    # The trace of a symmetric square is ((tr A)^2+tr(A^2))/2.
    # Average over proper signed axis permutations acting on every color copy.
    values = []
    for p in permutations(range(3)):
        sign = (-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3))
        for x, y in product([-1, 1], repeat=2):
            u = [x, y, sign*x*y]
            t1 = 6*sum(u[i] for i in range(3) if p[i] == i)
            t2 = 6*sum(u[i]*u[p[i]] for i in range(3) if p[p[i]] == i)
            values.append((t1, F(t1*t1+t2, 2)))
    assert len(values) == 24 and sum(t for t, _ in values) == 0
    assert sum(t for _, t in values)/len(values) == 21
    print("Proper color rotations: 24, no invariants in degree one, 21 in degree two")


def transported_quadratic():
    # Rational orthogonal, with all orientations mixed. Work with unnormalized
    # coordinates for off-diagonal symmetric tensors to avoid any rounding.
    g = [2, -3, 0, 5, -6, 7]
    D = range(6)
    O = [[int(i == j) - F(2*g[i]*g[j], dot(g, g)) for j in D] for i in D]
    assert mul(O, transpose(O)) == [[int(i == j) for j in D] for i in D]
    I = list(combinations_with_replacement(D, 2))
    U = [[O[i][k]*O[j][l]+int(k != l)*O[i][l]*O[j][k] for k, l in I] for i, j in I]
    w = [1 if i == j else 2 for i, j in I]
    W = [[x*int(i == j) for i in range(len(I))] for j, x in enumerate(w)]
    assert mul(mul(transpose(U), W), U) == W
    hs = sum(F(w[i], w[j])*U[i][j]**2 for i in range(len(I)) for j in range(len(I)))
    assert hs/2 == F(21, 2)
    # A non-selfadjoint cross pairing. Projecting on only one side leaves
    # a first-order term. The Schur residual has two factors of h.
    p = [i-10 for i in range(len(I))]
    z = [(i*i) % 11 for i in range(len(I))]
    cross = dot(p, [dot(r, z) for r in inverse(U)])
    for q in (2, 7, 19, 43):
        h = F(1, q)
        for base in (1, q**3):
            a = [[base*x for x in row] for row in U]
            b = [base*h*x for x in z]
            c = [base*h*x for x in p]
            residual = base*h*h*(cross+3)-dot(c, [dot(r, b) for r in inverse(a)])
            assert residual == 3*base*h*h
    print("Quadratic transport: exact isometry, half squared norm", hs/2,
          "and rank-21 Schur residual")


def moments():
    # LDL pivots are strictly positive also when the energy interval starts at zero.
    for a, b in ((0, 1), (1, 3), (F(17, 11), F(19, 11))):
        n = 9
        G = [[F(b**(8+i+j)-a**(8+i+j), (8+i+j)*5040)
              for j in range(n)] for i in range(n)]
        assert G[0][0] == F(b**8-a**8, 40320)
        for k in range(n):
            assert G[k][k] > 0
            for i in range(k+1, n):
                for j in range(k+1, n):
                    G[i][j] -= G[i][k]*G[k][j]/G[k][k]
    print("Positive moment matrices on three spectral bands through shift order eight")


if __name__ == "__main__":
    projected_dimension()
    transported_quadratic()
    moments()
