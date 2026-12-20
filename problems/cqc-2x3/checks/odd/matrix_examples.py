"""Independent matrix construction of the six examples in Section 7.

Compute characteristic polynomials, marginals, projectors, overlaps and
probabilities over Q(i, sqrt(3)). Decimal logarithms give a second numerical
test. The rigorous bit intervals are in examples.py.
"""
from dataclasses import dataclass
from decimal import Decimal, getcontext
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")

getcontext().prec = 72
D = Decimal


def dec(q):
    return D(q.numerator) / D(q.denominator)


@dataclass(frozen=True)
class Quad:
    """a + b sqrt(3) + i(c + d sqrt(3))"""

    a: F = 0
    b: F = 0
    c: F = 0
    d: F = 0

    def __add__(self, other):
        u = as_quad(other)
        return Quad(self.a + u.a, self.b + u.b, self.c + u.c, self.d + u.d)

    __radd__ = __add__

    def __neg__(self):
        return Quad(-self.a, -self.b, -self.c, -self.d)

    def __sub__(self, other):
        return self + -other

    def __mul__(self, other):
        u = as_quad(other)
        a, b, c, d = self.a, self.b, self.c, self.d
        return Quad(
            a*u.a + 3*b*u.b - c*u.c - 3*d*u.d,
            a*u.b + b*u.a - c*u.d - d*u.c,
            a*u.c + 3*b*u.d + c*u.a + 3*d*u.b,
            a*u.d + b*u.c + c*u.b + d*u.a,
        )

    __rmul__ = __mul__

    def adj(self):
        return Quad(self.a, self.b, -self.c, -self.d)

    def real(self):
        assert self.c == self.d == 0
        return dec(self.a) + dec(self.b)*D(3).sqrt()


def as_quad(x):
    return x if isinstance(x, Quad) else Quad(F(x))


def identity(n):
    return [[Quad(int(i == j)) for j in range(n)] for i in range(n)]


def mm(A, B):
    return [[sum(a*b for a, b in zip(r, c)) for c in zip(*B)] for r in A]


def add(*matrices):
    return [[sum(col) for col in zip(*rows)] for rows in zip(*matrices)]


def scale(k, A):
    return [[k*x for x in row] for row in A]


def kron(A, B):
    return [[a*b for a in r for b in s] for r in A for s in B]


def projector(v, den=1):
    return [[as_quad(x)*as_quad(y).adj()*F(1, den) for y in v] for x in v]


def tr(A):
    return sum(A[i][i] for i in range(len(A)))


def check_basis(P, Q):
    n = len(P)
    for basis in (P, Q):
        assert len(basis) == n and add(*basis) == identity(n)
        for m in basis:
            assert tr(m) == Quad(1) and mm(m, m) == m
    for p, q in product(P, Q):
        assert tr(mm(p, q)) == Quad(F(1, n))


def check_char(A, *factors):
    n = len(A)
    assert tr(A) == Quad(1)
    assert all(A[i][j] == A[j][i].adj() for i, j in product(range(n), repeat=2))
    coefficients = [1]
    for p in factors:
        C = [0]*(len(p) + len(coefficients) - 1)
        for i, a in enumerate(coefficients):
            for j, b in enumerate(p):
                C[i+j] += a*b
        coefficients = C
    assert len(coefficients) == n+1
    B = identity(n)
    for j in range(1, n+1):
        B = mm(A, B)
        assert tr(B) == Quad(-j*coefficients[j])
        B = add(B, scale(coefficients[j], identity(n)))
    assert B == scale(0, identity(n))


def entropy(v):
    assert min(v) >= 0 and abs(sum(v)-1) < D('1e-65')
    return -sum(x*x.ln() for x in v if x)/D(2).ln()


def table(rho, P, Q, mean, empty):
    law = [[tr(mm(rho, kron(p, q))) for q in Q] for p in P]
    assert sum(map(sum, law)) == Quad(1)
    assert sum(law[0])-sum(law[1]) == Quad(mean)
    assert sum(x == Quad() for row in law for x in row) == int(empty)
    if empty:
        assert law[1][0] == Quad()
    v = [[x.real() for x in row] for row in law]
    return (entropy(list(map(sum, v))) + entropy(list(map(sum, zip(*v))))
            - entropy([x for row in v for x in row]))


i = Quad(0, 0, 1)
omega = Quad(F(-1, 2), 0, 0, F(1, 2))
X = [projector([1, s], 2) for s in (1, -1)]
Z = [projector(v) for v in identity(2)]
Q = [projector([1, w, w*w], 3) for w in (Quad(1), omega, omega*omega)]
R = [projector(v) for v in identity(3)]
check_basis(X, Z)
check_basis(Q, R)

psi = projector([5, 3, 4*i, 5, -3, -4*i], 100)
line = projector([0, 4, -3*i], 25)
cases = [
    ('.25', '.12', '.25', '.32', '.05', 467638753645, 384626269623),
    ('.48', '.20', '.48', '.18', '.05', 372576689061, 323198971375),
    ('.012', '.01', '.9995', '.0001', '.0001', 632960625, 900196730),
]


def run(x, y, z, t, e, target):
    p, h, b = (1-e)*t, (1-e)*(1-t), e/6
    length2 = x*x + y*y + z*z
    assert h > 0 and 0 < length2 < h*h and p > 0 and b >= 0
    qubit = [[Quad(h+z), Quad(x, 0, -y)], [Quad(x, 0, y), Quad(h-z)]]
    rho = add(scale(p, psi), scale(F(1, 2), kron(qubit, line)), scale(b, identity(6)))
    A = [[sum(rho[3*j+k][3*l+k] for k in range(3)) for l in range(2)] for j in range(2)]
    B = [[sum(rho[3*k+j][3*k+l] for k in range(2)) for l in range(3)] for j in range(3)]
    check_char(rho, [1, -p-b], [1, -h-2*b, (h/2+b)**2-length2/4], *([[1, -b]]*3))
    check_char(A, [1, -1, (1-length2)/4])
    check_char(B, [1, -h-2*b], *([[1, -p/2-2*b]]*2))
    L = dec(length2).sqrt()
    sa = entropy([(1+L)/2, (1-L)/2])
    sb = entropy([dec(h+2*b)] + [dec(p/2+2*b)]*2)
    sab = entropy([dec(p+b), dec(h/2+b)+L/2, dec(h/2+b)-L/2] + [dec(b)]*3)
    gap = (sa+sb-sab-table(rho, X, R, x, e == 0)-table(rho, Z, Q, z, False))
    assert target < gap*10**12 < target+1
    print("rank", 3 if e == 0 else 6, "bit gap", gap)


if __name__ == "__main__":
    for x, y, z, t, e, a, b in cases:
        for noise, target in [('0', a), (e, b)]:
            run(*map(F, (x, y, z, t, noise)), target)
