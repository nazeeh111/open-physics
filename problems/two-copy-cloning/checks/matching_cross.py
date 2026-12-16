#!/usr/bin/env python3
"""Independent calculation for the fixed positions in matching.tex.

Rational enclosures of parameters from the isolating intervals suffice.
Use explicit row blocks, a numerical inverse computed in the rationals
with a proved residual bound, and positive integer leading minors on
each 15-dimensional complement. There are no floating-point operations.
"""
from fractions import Fraction as F
from itertools import permutations, product

if not __debug__:
    raise SystemExit("Verification requires enabled assertions.")


class Ball:
    def __init__(self, mid, rad=0):
        assert F(rad) >= 0
        self.m, self.r = F(mid), F(rad)

    @classmethod
    def box(cls, a, b):
        x, y = F(a), F(b)
        return cls((x+y)/2, (y-x)/2)

    @staticmethod
    def cast(y):
        if isinstance(y, Ball):
            return y
        assert isinstance(y, (F, int))
        return Ball(y)

    def __neg__(self):
        return Ball(-self.m, self.r)

    def __add__(self, y):
        y = self.cast(y)
        return Ball(self.m+y.m, self.r+y.r)

    __radd__ = __add__

    def __sub__(self, y):
        return self+(-y)

    def __rsub__(self, y):
        return (-self)+y

    def __mul__(self, y):
        y = self.cast(y)
        return Ball(self.m*y.m, abs(self.m)*y.r+(abs(y.m)+y.r)*self.r)

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = self.cast(y)
        assert abs(y.m) > y.r
        return self*Ball(1/y.m, (y.r/abs(y.m))/(abs(y.m)-y.r))

    def __rtruediv__(self, y):
        return self.cast(y)/self

    def upper(self):
        return abs(self.m)+self.r


def boxes():
    # Slightly wider boxes than in the derivation of the three tests.
    yield (Ball("5.186036232798104", "1e-15"), Ball("0.71696457461172", "1e-14"),
           Ball(1), (7, 13, 58, -2, -1))
    yield (Ball("5.197042499290087", "1e-15"), Ball("0.74181604574148", "1e-14"),
           Ball.box("0.090670889", "0.090670890"), (10, 10, 60, -5, -5))
    yield (Ball("5.199483870196409", "1e-15"), Ball("0.74705704391896", "1e-14"),
           Ball(0), (10, 10, 60, -5, -5))


def directions(t, p, m, c):
    # Divide by the first coordinate. The complex harmonic is
    # A + i sin(theta) B and has modulus L at a contact.
    x = 2*c*c-1
    A = t*(1+6*x-3*(2*x*x-1))/8+p*m*(1+6*c+9*x)/32
    B = t*(12*c-12*c*x)/8+p*m*(6+18*c)/32
    L = 1-p*(1-m/2)*(5+3*c)/8
    assert (L-A).m > (L-A).r
    assert abs((A*A+(1-c*c)*B*B-L*L).m) <= (A*A+(1-c*c)*B*B-L*L).r
    for e in ((L-A)/B, -(L+A)/B):
        yield [Ball(1)]+[c+e]*3+([c+e]+[x+2*c*e]*3)*3


def matrices(t, p, m, fixed, sol):
    a, b, c, P, Q = [Ball(F(z, 500)) for z in fixed]
    d, x, y, u, v, h, j = sol
    q = -p*(1-m/2)/16
    e = 1+4*q-3*(a+b+c+2*d)
    r, z = q-x-2*y, q-u-2*v
    blocks = (
        ((e, x, x, x), (x, a, u, u), (x, u, a, u), (x, u, u, a)),
        ((b, r, y, y), (r, c, v, v), (y, v, d, z), (y, v, z, d)),
        ((b, y, r, y), (y, d, v, z), (r, v, c, v), (y, z, v, d)),
        ((b, y, y, r), (y, d, z, v), (y, z, d, v), (r, v, v, c)),
    )
    for i, k in permutations(range(4), 2):
        check = sum(block[i][k] for block in blocks)-q
        assert abs(check.m) <= check.r
    M = [[blocks[i//4][i % 4][k % 4] if i//4 == k//4 else Ball(0)
          for k in range(16)] for i in range(16)]
    V = [[Ball(0) for _ in range(16)] for _ in range(16)]
    signs = ((1, 1, 1, 1), (1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1))
    for i, k in product(range(4), repeat=2):
        V[5*i][5*k] = t*signs[i][k]/8
    for i in range(16):
        V[0][i] += p*m/64
        V[i][0] += p*m/64
    for i, k in permutations((1, 2, 3), 2):
        for l, r, w in ((i, k, h/2), (i, 5*k, P), (i, 4*k+i, j), (5*i, 4*i+k, Q)):
            for r0, s0 in ((l, r), (r, l)):
                V[r0][s0] += w
                V[r0//4+4*(r0 % 4)][s0//4+4*(s0 % 4)] -= w
    for sign in (-1, 1):
        yield [[v+sign*w for v, w in zip(a, b, strict=True)]
               for a, b in zip(M, V, strict=True)]


def invert(M):
    # Exact inverse of a rational matrix.
    R = range(len(M))
    A = [row+[F(i == j) for j in R] for i, row in enumerate(M)]
    for i in R:
        k = next(j for j in range(i, len(M)) if A[j][i])
        A[i], A[k] = A[k], A[i]
        A[i] = [v/A[i][i] for v in A[i]]
        for j in R:
            if i != j:
                A[j] = [v-A[j][i]*w for v, w in zip(A[j], A[i], strict=True)]
    return [row[len(M):] for row in A]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def solve(eq):
    R = range(7)
    b = eq([Ball(0)]*7)
    M = [eq([Ball(int(i == j)) for i in R]) for j in R]
    M = [[M[j][i]-b[i] for j in R] for i in R]
    H = invert([[v.m for v in row] for row in M])
    x = [-dot(row, [v.m for v in b]) for row in H]
    normH = max(sum(map(abs, row)) for row in H)
    normR = max(sum(v.r for v in row) for row in M)
    assert normH*normR < 1
    residual = max((dot(M[i], x)+b[i]).upper() for i in R)
    rad = normH*residual/(1-normH*normR)
    assert rad < F(1, 10**6)
    return [Ball(v, rad) for v in x]


def positive(X):
    # Bound the rounding and data errors by the infinity norm.
    R = range(15)
    scale = 10**14
    M = [[round(v.m*scale) for v in row] for row in X]
    margin = 1+max(int(sum(v.r for v in row)*scale+15) for row in X)
    assert margin*1000 < scale
    for i in R:
        M[i][i] -= margin
    assert all(M[i][j] == M[j][i] for i in R for j in R)
    previous = 1
    for k in R:
        a = M[k][k]
        assert a > 0
        for i, j in product(range(k+1, 15), repeat=2):
            M[i][j], rem = divmod(a*M[i][j]-M[i][k]*M[k][j], previous)
            assert rem == 0
        previous = a
    return margin


def check(s, c, mu, fixed):
    t, p = 2/s, 16/(s*(s-1))
    u, v = directions(t, p, mu, c)

    def equations(x):
        A, B = matrices(t, p, mu, fixed, x)
        return [dot(A[i], u) for i in (3, 15, 0, 8)]+[dot(B[i], v) for i in (5, 2, 0)]

    x = solve(equations)
    out = []
    for mat, w in zip(matrices(t, p, mu, fixed, x), (u, v), strict=True):
        assert all(abs(dot(row, w).m) <= dot(row, w).r for row in mat)
        # Restrict Q - I/2000 to the columns e_i - w_i e_0.
        for i in range(16):
            mat[i][i] -= F(1, 2000)
        X = [[mat[i][j]-w[i]*mat[0][j]-mat[i][0]*w[j]+w[i]*w[j]*mat[0][0]
              for j in range(1, 16)] for i in range(1, 16)]
        out.append(positive(X))
    print("Two complements, 30 positive minors, error charges in 10^-14 units", *out)


if __name__ == "__main__":
    for data in boxes():
        check(*data)
