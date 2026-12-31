"""Exact checks for the +2 response in the comparable-triple argument.

Run with python3 -B check_triple.py. Only the standard library
is needed. The internal length unit makes the reference side one and the mass
fractions sum to one. Coordinates (x,y) represent the real point (x,sqrt(3)y).
For a complex scalar, (A,B) represents A + i sqrt(3) B.
"""
from fractions import Fraction as Q
from itertools import permutations


def product(z, w):
    a, b = z
    c, d = w
    return a*c - 3*b*d, a*d + b*c


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def plus(a, b):
    return [x+y for x, y in zip(a, b, strict=True)]


def scale(r, a):
    return [r*x for x in a]


def mv(matrix, x):
    return [dot(row, x) for row in matrix]


def solve(matrix, rhs):
    """Exact Gauss-Jordan elimination on a square nonsingular system."""
    n = len(rhs)
    rows = [list(map(Q, row + [b])) for row, b in zip(matrix, rhs, strict=True)]
    for j in range(n):
        i = next(p for p in range(j, n) if rows[p][j])
        rows[i], rows[j] = rows[j], rows[i]
        rows[j] = scale(1/rows[j][j], rows[j])
        for i in range(n):
            if i != j:
                rows[i] = plus(rows[i], scale(-rows[i][j], rows[j]))
    return [row[-1] for row in rows]


def check(weights, w):
    m = [Q(x, sum(weights)) for x in weights]
    # Project the equilateral triangle onto the centered plane.
    x, y = [0, 1, Q(1, 2)], [0, 0, Q(1, 2)]
    a = [v[i] - dot(m, v) for i in range(3) for v in (x, y)]
    G = [q*r for q in m for r in (1, 3)]
    def inner(u, v):
        return sum(g*b*c for g, b, c in zip(G, u, v, strict=True))
    # B is J / sqrt(3). L is built from the three squared-length variations.
    B = [[Q(0)]*6 for _ in range(6)]
    L = [[Q(0)]*6 for _ in range(6)]
    for i in range(3):
        B[2*i][2*i+1], B[2*i+1][2*i] = -1, Q(1, 3)
        for j in range(3):
            if i == j:
                continue
            e = [a[2*i+k]-a[2*j+k] for k in range(2)]
            assert e[0]**2 + 3*e[1]**2 == 1
            for k in range(2):
                for h in range(2):
                    t = 3*m[j]*e[k]*e[h]*(1+2*h)
                    L[2*i+k][2*i+h] += t
                    L[2*i+k][2*j+h] -= t
    s = sum(m[i]*m[j] for i in range(3) for j in range(i))
    D = 27*s/4  # Shape determinant alpha beta.
    assert mv(L, a) == scale(3, a)
    assert mv(L, mv(B, a)) == [0]*6
    assert sum(L[i][i] for i in range(6)) == 6
    assert sum(L[i][j]*L[j][i] for i in range(6) for j in range(6)) == 18-2*D
    # The forcing W at +2 is -(ww^T a)/8.
    W = [-w[k]*(w[0]*a[2*i]+3*w[1]*a[2*i+1])/8
         for i in range(3) for k in range(2)]
    # Write Y = b + i sqrt(3) c. Solve (-4I+4iJ-L)Y = LW
    # on centered lists, imposing the two centering equations in each block.
    A = [[-4*int(i == j)-L[i][j] for j in range(6)] for i in range(6)]
    mat = [A[i]+scale(-12, B[i]) for i in range(6)]
    mat.extend(scale(4, B[i])+A[i] for i in range(6))
    rhs = mv(L, W)+[0]*6
    for block in (0, 6):
        for h in (0, 1):
            row = [Q(0)]*12
            for i in range(3):
                row[block+2*i+h] = m[i]
            mat[block+4+h] = row
            rhs[block+4+h] = 0
    ans = solve(mat, rhs)
    b, c = ans[:6], ans[6:]
    u = plus(b, W)  # S = u + i sqrt(3) c.
    t, v = mv(L, u), mv(L, c)
    assert t == plus(scale(-4, b), scale(-12, mv(B, c)))
    assert v == plus(scale(-4, c), scale(4, mv(B, b)))
    assert inner(a, u) == inner(a, c) == 0
    assert any(t) and any(v)
    assert mv(B, t) == scale(-1, v) and scale(3, mv(B, v)) == t
    observed = (inner(u, t)-3*inner(c, v), inner(u, v)+inner(c, t))
    # Independent closed expression with the first edge horizontal.
    C = [Q(0), Q(0)]
    for i in range(3):
        z = a[2*i:2*i+2]
        C = plus(C, scale(m[i], product(z, z)))
    J0 = inner(a, a)
    assert J0 == s
    assert C[0]**2 + 3*C[1]**2 < J0**2
    Cbar = [C[0], -C[1]]
    moment = plus(C, scale(-1/J0, product(Cbar, Cbar)))
    w2 = product(w, w)
    predicted = scale(-3*D/(16*(D+12)**2), product(product(w2, w2), moment))
    assert list(observed) == predicted
    assert any(observed) == (len(set(weights)) > 1)
    return D, observed


if __name__ == "__main__":
    families = [(1, 1, 1), (1, 1, 2), (2, 3, 5), (1, 2, 10**6),
                (1, 1, 50), (1, 1, 51), (1, 10**6, 10**6+1)]
    directions = [(1, 0), (0, 1), (1, 1), (-2, 3)]
    count = 0
    for family in families:
        for weights in sorted(set(permutations(family))):
            for w in directions:
                check(weights, w)
                count += 1
    print(count, "exact centered +2 solves and +4 coefficients passed")
    for weights in [(1, 1, 1), (2, 3, 5), (1, 1, 50), (1, 1, 51)]:
        D, coefficient = check(weights, (1, 0))
        print(weights, "alpha beta =", D, "Q4 =", *coefficient)
