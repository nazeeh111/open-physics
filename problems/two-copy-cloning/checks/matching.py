#!/usr/bin/env python3
"""Exact checks for the fixed-position matching theorem.

Only rational interval arithmetic is used. Algebraic equalities on the
two null directions follow from the stationary point proof in the paper.
All divisions round outwards at 40 decimal places.
Run with ordinary Python, without -O.
"""
from itertools import product
from math import isqrt

if not __debug__:
    raise SystemExit("Verification requires enabled assertions.")

SCALE = 10**40


def up(a, b):
    return -((-a)//b)


class I:
    """Closed intervals with integer endpoints in fixed units."""

    def __init__(self, lo, hi):
        assert isinstance(lo, int) and isinstance(hi, int) and lo <= hi
        self.lo, self.hi = lo, hi

    @staticmethod
    def of(a):
        if isinstance(a, I):
            return a
        assert isinstance(a, int)
        return I(SCALE*a, SCALE*a)

    def __add__(self, b):
        b = I.of(b)
        return I(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, b):
        return self+(-b)

    def __rsub__(self, b):
        return -self+b

    def __mul__(self, b):
        b = I.of(b)
        p = [x*y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return I(min(p)//SCALE, up(max(p), SCALE))

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = I.of(b)
        assert b.lo > 0
        p = [(x*SCALE, y) for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return I(min(x//y for x, y in p), max(up(x, y) for x, y in p))

    def __rtruediv__(self, b):
        return I.of(b)/self

    def __pow__(self, n):
        assert isinstance(n, int) and n > 0
        a = self
        for _ in range(n-1):
            a = a*self
        return a

    def root(self):
        assert self.lo >= 0
        return I(isqrt(self.lo*SCALE), isqrt(self.hi*SCALE)+1)

    def inside(self, a, b, d):
        assert a*SCALE < d*self.lo <= d*self.hi < b*SCALE

    def sign(self):
        assert self.lo > 0 or self.hi < 0
        return 1 if self.lo > 0 else -1


def bracket(a, f):
    """Test a sign change at consecutive decimals."""
    p, q = a.split(".")
    unit = SCALE//(10**len(q))
    assert unit*10**len(q) == SCALE
    n = int(p+q)*unit
    assert f(I(n, n)).sign() == -f(I(n+unit, n+unit)).sign()
    return I(n, n+unit)


def contact():
    # Fixed s. Solve n - mu d = n' - mu d' = 0.
    s = bracket("5.197042499290087486234295", lambda v: v**3-2*v**2-17*v+2)
    t = 2/s
    p = (2-t-t*t)/2

    def data(c):
        g = (5+3*c)/8
        gp = I.of(3)/8
        m = (8+12*c-9*c**3-3*c**4)/16
        mp = (12-27*c*c-12*c**3)/16
        mpp = (-54*c-36*c*c)/16
        n = t*t*(1-3*c**4/4)-(1-p*g)**2
        d = p*(g*(1-p*g)-t*m)
        np = -3*t*t*c**3+2*p*gp*(1-p*g)
        dp = p*(gp*(1-2*p*g)-t*mp)
        npp = -9*t*t*c*c-2*(p*gp)**2
        dpp = p*(-2*p*gp**2-t*mpp)
        return n, d, np*d-n*dp, npp*d-n*dpp

    c = bracket("0.74181604574148", lambda v: data(v)[2])
    n, d, _, derivative = data(c)
    assert n.lo > 0 and d.lo > 0 and derivative.hi < 0
    mu = n/d
    mu.inside(90670889, 90670890, 10**9)
    return t, p, mu, c, (10, 10, 60, -5, -5)


def original():
    def s(c):
        return (9*c*c+2*c**3-4)/(1-2*c**3)

    def f(c):
        a = s(c)
        return -a**3+a*a+14*a+12+6*(a+4)*c-18*c**3-3*(a+1)*c**4

    c = bracket("0.716964574611721728563374", f)
    a = s(c)
    a.inside(51860362327981040, 51860362327981041, 10**16)
    return 2/a, 16/(a*(a-1)), I.of(1), c, (7, 13, 58, -2, -1)


def relaxed():
    def s(c):
        return 1+(4-3*c**4).root()/c**3

    def f(c):
        a = s(c)
        return a*(a-1)-10-6*c-(a-1)**2*c**3

    c = bracket("0.747057043918962442914951", f)
    a = s(c)
    a.inside(51994838701964090, 51994838701964091, 10**16)
    return 2/a, 16/(a*(a-1)), I.of(0), c, (10, 10, 60, -5, -5)


def constants(t, p, mu, c):
    # The maximizing second harmonic C = t D + (p mu/2) m0^2.
    u = (1-c*c).root()
    x, y = 2*c*c-1, 2*c*u
    re = t*(1+6*x-3*(x*x-y*y))/8+p*mu*(1+6*c+9*x)/32
    im = t*(6*y-6*x*y)/8+p*mu*(6*u+9*y)/32
    assert re.lo > 0 and im.lo > 0
    ca2 = re/(re**2+im**2).root()
    ca = ((1+ca2)/2).root()
    sa = ((1-ca2)/2).root()
    m1, m2 = ca*c+sa*u, ca*u-sa*c
    assert m1.lo > 0 and (3*m2-sa).lo > 0
    assert x.lo > 0 and (3-25*x).lo > 0 and (100*y-99).lo > 0
    a, b = 2*m1*m2/y, 2*ca*sa/y
    assert a.lo > 0 and b.lo > 0 and (7-5*(a+b)).lo > 0 and (5*a*b-2).lo > 0
    assert (1-a*a-b*b).lo > 0
    return (ca, m1, ca*x+sa*y), (-sa, m2, ca*y-sa*x)

G = range(4)
PAIRS = list(product(G, repeat=2))
N = range(16)
ZERO = I.of(0)


def form(t, p, mu, fixed, params):
    d, x, y, r, v, h, j = params
    g = p*(1-mu/2)
    a0, a1, a2, b1, b2 = (I.of(i)/500 for i in fixed)
    w = -g/16-x-2*y
    z = -g/16-r-2*v
    e = 1-g/4-3*(a0+a1+a2+2*d)

    def block(a, b, l):
        if b == l:
            if a == 0:
                return e if b == 0 else a0
            return a1 if b == 0 else a2 if a == b else d
        if b > l:
            b, l = l, b
        if b == 0:
            return x if a == 0 else w if a == l else y
        return r if a == 0 else v if a in (b, l) else z

    def raw(a, b, c, l):
        if a == 0 and b:
            if c == 0 and l and l != b:
                return h/2
            if c and c != b:
                if l == c:
                    return b1
                if l == b:
                    return j
        if a and a == b == c and l and l != a:
            return b2
        return ZERO

    def cross(a, b, c, l):
        val = raw(a, b, c, l)+raw(c, l, a, b)-raw(b, a, l, c)-raw(l, c, b, a)
        if a == b and c == l:
            val += t*(1 if a == c or not a or not c else -1)/8
        return val+p*mu*((a == b == 0)+(c == l == 0))/64

    U = [[block(a, b, l) if a == c else ZERO for c, l in PAIRS] for a, b in PAIRS]
    V = [[cross(a, b, c, l) for c, l in PAIRS] for a, b in PAIRS]
    return [[[U[a][b]+sign*V[a][b] for b in N] for a in N] for sign in (-1, 1)]


def divide(a, b):
    return a/b if b.sign() == 1 else (-a)/(-b)


def solve(L, rhs):
    a = [r+[x] for r, x in zip(L, rhs, strict=True)]
    dim = len(a)
    for i in range(dim):
        k = max(range(i, dim), key=lambda h: abs(a[h][i].lo+a[h][i].hi))
        a[k], a[i] = a[i], a[k]
        a[i] = [divide(t, a[i][i]) for t in a[i]]
        for h in range(dim):
            if i == h:
                continue
            a[h] = [x-a[h][i]*y for x, y in zip(a[h], a[i], strict=True)]
    return [r[-1] for r in a]


def test_positive(M):
    a = [r[:] for r in M]
    pivots = []
    for i in N:
        pivot = a[i][i]
        assert pivot.lo > 0, (i, pivot.lo, pivot.hi)
        pivots.append(pivot.lo)
        for j in range(i+1, 16):
            b = a[j][i]/pivot
            for k in range(i+1, 16):
                a[j][k] = a[j][k]-b*a[i][k]
    return min(pivots)*10**6//SCALE


def check(case):
    t, p, mu, root, fixed = case()
    print(case.__name__)
    assert p.hi < SCALE and (p*(2/t)*(2/t-1)-16).lo <= 0 <= (p*(2/t)*(2/t-1)-16).hi
    c, s = constants(t, p, mu, root)
    vecs = [[u[int(i != 0)+int(j != 0)] for i, j in PAIRS] for u in (c, s)]

    def equations(par):
        minus, plus = form(t, p, mu, fixed, par)
        return [sum(M[i][j]*q[j] for j in N)
                for M, q, rows in ((minus, vecs[0], (0, 1, 4, 5)), (plus, vecs[1], (0, 1, 5)))
                for i in rows]

    ids = range(7)
    zero = equations([ZERO]*7)
    values = [equations([I.of(int(k == i)) for k in ids]) for i in ids]
    m = [[values[j][i]-zero[i] for j in ids] for i in ids]
    sol = solve(m, [-v for v in zero])
    print("Enclosures times 10^6, rounded out")
    print([(v.lo*10**6//SCALE, up(v.hi*10**6, SCALE)) for v in sol])
    for mat, q in zip(form(t, p, mu, fixed, sol), vecs, strict=True):
        # The seven equations are enforced by construction. For all ten
        # orbits this is also an interval consistency check.
        for row in mat:
            v = sum(a*b for a, b in zip(row, q, strict=True))
            assert v.lo <= 0 <= v.hi
        # Positivity on q-perp with a margin of 1/2000.
        M = [[mat[i][j]+q[i]*q[j]/64-I.of(int(i == j))/2000 for j in N] for i in N]
        print("16 pivots, smallest times 10^6 rounded down", test_positive(M))


if __name__ == "__main__":
    for row in (original, contact, relaxed):
        check(row)
    print("90670889/10^9 < matching threshold < 90670890/10^9")
