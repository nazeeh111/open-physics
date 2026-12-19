"""Recompute the quantum examples with exact matrix and interval arithmetic."""
from fractions import Fraction as F
from functools import cache
from math import lcm

def require(p, text):
    if not p:
        raise ArithmeticError(text)


# Basis 1, omega, i, i omega with omega^2+omega+1=0.
O, I, W, J = [(x, 0, 0, 0) for x in (0, 1)]+[(0, 1, 0, 0), (0, 0, 1, 0)]


def plus(*xs):
    return tuple(map(sum, zip(*xs)))


def scale(x, a):
    return tuple(x*k for k in a)


def conj(t):
    a, b, c, d = t
    return a-b, -b, d-c, d


def mul(t, u):
    a, b, c, d = t
    p, q, r, s = u
    return (a*p-b*q-c*r+d*s, a*q+b*p-b*q-c*s-d*r+d*s,
            a*r-b*s+c*p-d*q, a*s+b*r-b*s+c*q+d*p-d*q)


def scalar(t):
    require(t[1:] == (0, 0, 0), "rational trace")
    return F(t[0])


def build(n, f):
    return tuple(tuple(f(i, j) for j in range(n)) for i in range(n))


def eye(n):
    return build(n, lambda i, j: I if i == j else O)


def mat(a, b):
    return build(len(a), lambda i, j: plus(*(mul(v, b[k][j]) for k, v in enumerate(a[i]))))


def tr(a):
    return scalar(plus(*(r[i] for i, r in enumerate(a))))


def times(s, a):
    return build(len(a), lambda i, j: scale(s, a[i][j]))


def add(*terms):
    return build(len(terms[0]), lambda i, j: plus(*(t[i][j] for t in terms)))


def kron(a, b):
    n = len(b)
    return build(n*len(a), lambda i, j: mul(a[i//n][j//n], b[i%n][j%n]))


def check(a):
    n = len(a)
    require(tr(a) == 1 and a == build(n, lambda i, j: conj(a[j][i])), "trace and adjoint")


def pair(u, v):
    n = len(u)
    for basis in (u, v):
        require(len(basis) == n and add(*basis) == eye(n), "resolution")
        for i, a in enumerate(basis):
            check(a)
            for j, b in enumerate(basis):
                require(mat(a, b) == (a if i == j else times(0, a)), "projection product")
    for a in u:
        for b in v:
            require(tr(mat(a, b)) == F(1, n), "overlap")


X, Y, Z = ((O, I), (I, O)), ((O, scale(-1, J)), (J, O)), ((I, O), (O, scale(-1, I)))


def qubit(x, y, z):
    require(x*x+y*y+z*z <= 1, "Bloch radius")
    return times(F(1, 2), add(eye(2), times(x, X), times(y, Y), times(z, Z)))


MUB = [[times(F(1, 2), add(eye(2), times(s, t))) for s in (1, -1)] for t in (X, Y, Z)]
Q = [build(3, lambda i, j: I if i == k == j else O) for k in range(3)]
R = [build(3, lambda i, j: scale(F(1, 3), (I, W, conj(W))[k*(i-j) % 3])) for k in range(3)]

def char(a):
    # Newton identities on an integer multiple of the Hermitian input.
    n = len(a)
    d = lcm(*(F(x).denominator for r in a for e in r for x in e))
    b = build(n, lambda i, j: tuple(int(x*d) for x in a[i][j]))
    require(b == times(d, a), "denominator")
    t, y, c = eye(n), [O], [I]
    for k in range(1, n+1):
        t = mat(t, b)
        y.append(plus(*(r[j] for j, r in enumerate(t))))
        s = plus(*(mul(c[k-i], y[i]) for i in range(1, k+1)))
        require(conj(s) == s and all(v % k == 0 for v in s), "real integral coefficients")
        c.append(tuple(-v//k for v in s))
    return d, c


def spectrum(a):
    check(a)
    d, c = char(a)
    while c[-1] == O:
        c.pop()
    n = len(c)-1
    def sign(t, m):
        r = I
        for i, h in enumerate(c[1:], 1):
            r = plus(scale(t*d, r), scale(m**i, h))
        # A real element a+b omega+i c+i d omega has b=0, d=2c.
        # Its value is a-c sqrt(3).
        x, y, z, w = r
        require(y == 0 and w == 2*z, "real polynomial value")
        if x*x > 3*z*z:
            return (x > 0)-(x < 0)
        return (z < 0)-(z > 0)
    for k in range(4, 19):
        m = 2**k
        roots = []
        prev = sign(0, m)
        for t in range(1, m+1):
            w = sign(t, m)
            if not w:
                roots.append((F(t, m),)*2)
            elif prev*w < 0:
                l, r, M = t-1, t, m
                for _ in range(58):
                    b = l+r
                    l, r, M = 2*l, 2*r, 2*M
                    y = sign(b, M)
                    if not y:
                        l = r = b
                        break
                    if y == w:
                        r = b
                    else:
                        l = b
                roots.append((F(l, M), F(r, M)))
            prev = w
        if len(roots) == n and all(0 < l <= h <= 1 for l, h in roots):
            require(all(x[1] < y[0] for x, y in zip(roots, roots[1:])), "distinct roots")
            return roots
    raise ArithmeticError("all examples must have simple nonzero roots in (0,1]")


def series(t):
    require(0 <= t <= F(1, 3), "log series")
    lo = 2*sum(t**(2*j+1)/(2*j+1) for j in range(19))
    return lo, lo+2*t**39/(39*(1-t*t))


LN = series(F(1, 3))
D = 10**15


@cache
def neg(x):
    require(0 < x <= 1, "positive logarithm argument")
    k = 0
    while x < F(1, 2):
        k += 1
        x *= 2
    l, h = series((1-x)/(1+x))
    return k*LN[0]+l, k*LN[1]+h


class Ball:
    def __init__(self, l, h):
        require(l <= h, "directed bounds")
        self.l, self.h = l, h
    def __add__(self, x):
        if x == 0:
            return self
        return Ball(self.l+x.l, self.h+x.h)
    __radd__ = __add__
    def __sub__(self, x):
        return Ball(self.l-x.h, self.h-x.l)
    def __rmul__(self, x):
        require(x >= 0, "sign")
        return Ball(x*self.l, x*self.h)
    def ratio(self, x):
        require(x.l > 0 and self.l >= 0, "ratio")
        return Ball(self.l/x.h, self.h/x.l)
    def __repr__(self):
        d = 10**10
        return f"[{self.l*d//1},{-((-self.h*d)//1)}]"


def entropy(data):
    lo = hi = 0
    for p, q in data:
        if q:
            lo += (D*p*neg(q)[0]/LN[1])//1
            hi -= (-D*q*neg(p)[1]/LN[0])//1
        else:
            require(p == 0, "zero mass")
    return Ball(F(lo, D), F(hi, D))


def shannon(p):
    require(sum(p) == 1 and min(p) >= 0, "probability mass")
    return entropy((x, x) for x in p)


def table(rho, A, B):
    a = [[tr(mat(rho, kron(s, b))) for b in B] for s in A]
    return shannon(list(map(sum, a)))+shannon(list(map(sum, zip(*a))))-shannon(sum(a, []))


def run(params, rank):
    p, x, z, c, y = [F(v, 1000) for v in params]
    mix = [(p/2, qubit(x, 0, z), Q[0]), (p/2, qubit(z, 0, x), R[0]),
           ((1-p)/2, qubit(c, y, c), Q[1]), ((1-p)/2, qubit(c, y, c), R[1])]
    require(0 <= p <= 1, "mixing weight")
    rho = add(*(times(j, kron(a, b)) for j, a, b in mix))
    alpha = add(*(times(j, a) for j, a, _ in mix))
    tau = add(*(times(j, b) for j, _, b in mix))
    require(alpha == build(2, lambda i, j: plus(*(rho[3*i+t][3*j+t] for t in range(3)))),
            "partial trace A")
    require(tau == build(3, lambda i, j: plus(rho[i][j], rho[i+3][j+3])), "partial trace B")
    eig, ea, eb = map(spectrum, (rho, alpha, tau))
    require(len(eig) == rank, "rank")
    iq = entropy(ea)+entropy(eb)-entropy(eig)
    (xq, yq, zq), (xr, yr, zr) = [[table(rho, a, b) for a in MUB] for b in (Q, R)]
    a, b, y0 = xr+zq, xq+zr, yq+yr
    for u in (xr, zq, xq, zr):
        require(u.l > 0, "positive label")
    # The example with vanishing third coordinate is exactly uniform on Y.
    if y == 0:
        require(all(tr(mat(a,Y)) == 0 for _,a,_ in mix), "Y axis uniform")
        require(y0.l <= 0 <= y0.h, "Y")
        y0 = Ball(0, 0)
    r, t = b.ratio(a), y0.ratio(a)
    require(r.h < F(4, 5) and (iq-a).l > 0, "strict gap")
    require((r.l > F(29, 40) if y == 0 else r.h < F(1624834, 2241225) and t.l > F(2, 25)),
            "sufficient condition")
    print("parameters", params, "ranks", len(eig), len(ea), len(eb), flush=True)
    print("M", a, "C/M", r, "Y0/M", t, "Iq", iq, "G", iq-a, flush=True)
    for meas, u in ((Q, xq+zq), (R, xr+zr)):
        def entropic(i):
            terms = [(j*tr(mat(m, meas[i])), v) for j, v, m in mix]
            mass = sum(j for j, _ in terms)
            state = times(1/mass, add(*(times(j, v) for j, v in terms)))
            return mass*entropy(spectrum(state))
        jgap = entropy(ea)-sum(entropic(i) for i in range(3))-u
        require(jgap.h < 0, "Jensen sign")
        print("column difference", jgap, flush=True)


if __name__ == '__main__':
    for i in range(3):
        pair(MUB[i], MUB[(i+1) % 3])
    pair(Q, R)
    require(len(spectrum(Q[0])) == 1 and len(spectrum(MUB[1][0])) == 1, "singular control")
    require(shannon([F(1), F(0)]).l == 0, "zero Shannon control")
    print("Intervals in units of 10^-10. Information is in bits.")
    run([1000, 900, 100, 0, 0], 4)
    run([850, 200, 650, 340, 0], 6)
    run([460, 310, 720, 490, 88], 6)
