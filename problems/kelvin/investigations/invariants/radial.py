"""Integer enclosures of Gaussian potentials and the spherical-harmonic remainder.

All interval endpoints are integer multiples of 10^-24.
Only the Python standard library is required.
"""
from fractions import Fraction as F
from functools import cache
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")

S = 10**24


class I:
    __slots__ = ("l", "h")

    def __init__(self, l, h):
        assert type(l) is int and type(h) is int and l <= h
        self.l, self.h = l, h

    def __neg__(self):
        return I(-self.h, -self.l)

    def __add__(self, other):
        t = number(other)
        return I(self.l+t.l, self.h+t.h)

    __radd__ = __add__

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        if type(other) is int:
            return I(self.l*other, self.h*other) if other >= 0 else -self*(-other)
        t = number(other)
        v = self.l*t.l, self.l*t.h, self.h*t.l, self.h*t.h
        return I(min(v)//S, -(-max(v)//S))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if type(other) is int:
            assert other > 0
            return I(self.l//other, -(-self.h//other))
        t = number(other)
        assert t.l > 0
        return self*I(S*S//t.h, -(-S*S//t.l))

    def __rtruediv__(self, other):
        return number(other)/self

    def sq(self):
        return I((min(self.l**2, self.h**2) if self.l*self.h > 0 else 0)//S,
                 -(-max(self.l**2, self.h**2)//S))

    def sqrt(self):
        assert self.l >= 0
        return I(isqrt(self.l*S), isqrt(self.h*S)+1)

    def maximum(self):
        return max(-self.l, self.h)


def number(x):
    if isinstance(x, I):
        return x
    if type(x) is int:
        return I(x*S, x*S)
    assert isinstance(x, F)
    return I(x.numerator*S//x.denominator, -(-x.numerator*S//x.denominator))


def atan(m):
    t = sum(F((-1)**k, (2*k+1)*m**(2*k+1)) for k in range(22))
    return I(number(t).l, number(t+F(1, 45*m**45)).h)


pi = 16*atan(5)-4*atan(239)
sigma = number(F(159, 500))
a = 1/(4*sigma.sq())
u = (a/pi).sqrt()
k = 4*a*u/3


def heat(t):
    """Return exp(-at^2) and the Gaussian integral from 0 to t."""
    t = number(t)
    x = a*t.sq()
    assert x.h <= 23*S
    # exp(x), and sum (2x)^i/(2i+1)!!.
    l = h = m = n = S
    pl = ph = al = ah = 0
    for j in range(1, 100):
        pl += l
        ph += h
        al += m
        ah += n
        i, r = j*S, (2*j+1)*S
        l, h = l*x.l//i, -(-h*x.h//i)
        m, n = m*(2*x.l)//r, -(-n*(2*x.h)//r)
    # Ratios in either remaining tail are below 1/2.
    q = 1/I(pl, ph+2*h)
    return q, t*q*I(al, ah+2*n)


@cache
def radial(x):
    r = number(x)
    assert r.l > 0
    zl, jl = heat(1-r)
    zh, jh = heat(1+r)
    B = u*(jh+jl+(zh-zl)/(2*a*r))
    j0 = k*(zl-zh)/(4*a*r)
    j1 = k*(zl+zh)/(4*a*r)-j0/(2*a*r)
    j2 = j0-3*j1/(2*a*r)
    return B, j0, j1, j2, zl


B1, l0, l1, l2, _ = radial(F(1))
l3 = l1-5*l2/(2*a)
Lam, theta = number(F(161, 1000)), number(F(234, 1000))
alpha, beta = 20, number(F(21, 10))
C2 = F(441, 4)
c = F(3, 50)
t0 = F(1, 500)
small = F(1, 1000)
inner, outer = 1-small, 1+small


def constants():
    def ok(v):
        return v.l >= 0
    print("B(1), lambda[0:4] x10^10 down",
          *(w.l*10**10//S for w in (B1, l0, l1, l2, l3)))
    assert l1.l > l2.h > l3.h > 0
    assert ok(alpha*(Lam-l2)-Lam) and ok(beta*(Lam-l3)-Lam)
    assert alpha*S >= beta.h >= S
    assert ok(18**2-2*alpha*a*k)
    assert ok(number(C2*c*c)-l0)
    assert ok(2*B1-(1-(3*sigma-2*sigma*sigma.sq())/pi.sqrt())-2*c)
    assert ok(2-2*Lam/theta-C2*t0-F(403, 1000))
    # At r>2 the angular density is not used. Both j0 and |j2|
    # are at most k exp(-a)/(8a).
    m = k*heat(1)[0]/(8*a)
    assert ok(C2*(B1-radial(F(2))[0]).sq()
              -beta*(k+l0)-(alpha-beta)*5*m.sq()/l2)
    # Near r=1 use the derivative instead of the residual divided by A.
    d1 = 2*a*(l0-l1)-2*l1
    d2 = 2*a*(l1-l2)-3*l2
    second = k*a*number(12).sqrt()
    low = l1-number(F(d1.maximum(), S))*small-second*small**2/2
    high = number(F(d2.maximum(), S))+second*small
    assert low.l > 0
    assert ok(3*low-F(7, 10)) and ok(low-theta*outer**2)
    assert ok(C2*(3*low).sq()-beta*2*a*k-(alpha-beta)*5*high.sq()/l2)
    # For a centered ball of mass v>.98 the missing collar is cheap.
    assert F(99, 100)**3 < F(49, 50)
    assert ok(number(t0)-(radial(F(99, 100))[0]-B1+c)/50)
    # Lower bound on the derivative of the normalized ball interaction.
    # Use 0.4<=|z|<=1.2 and v>=.98. The derivative of the overlap
    # is |z|/(4 v^(4/3)) times (1-|z|^2/(4 v^(2/3))).
    mass = number(0)
    for j in range(40, 120):
        e = F(j+1, 100)
        mass += 3*k*heat(e)[0]*(e**3-F(j, 100)**3)/3*(F(j, 100)/4)*(1-e**2/(4*F(99, 100)**2))
    assert ok(mass-F(1, 20))
    assert F(1, 20)*F(1, 50) > F(403, 1000)*t0


def certify(lo, hi, depth=0):
    assert depth < 45
    x = (lo+hi)/2
    radius = number((hi-lo)/2)
    if hi < 1:
        A = radial(hi)[0]-B1
        radius3 = 1-lo**3
        slope = A.l >= number(F(7, 10)*(1-lo)).h if lo >= F(153, 200) else True
    else:
        A = B1-radial(lo)[0]
        radius3 = hi**3-1
        slope = A.l >= number(F(13, 20)*(hi-1)).h if hi <= F(11, 10) else True
    assert A.l > 0
    g = min(S, (A/(theta*radius3)).l)
    G = I(g, g)
    assert number(F(234,1000)*radius3*F(g,S)).h <= A.l
    _, j0, j1, j2, zl = radial(x)
    variance = (k-2*j0+l0-3*j1.sq()/l1
                -2*G*(k*zl-j0-3*j1)+G.sq()*(k-l0-3*l1))
    degree2 = 5*(j2-G*l2).sq()/l2
    cost = beta*variance+(alpha-beta)*degree2
    rhs = A*F(21, 2)-18*radius
    if slope and rhs.l > 0 and cost.h <= rhs.sq().l:
        return 1, depth
    left = certify(lo, x, depth+1)
    right = certify(x, hi, depth+1)
    return left[0]+right[0], max(left[1], right[1])


def run():
    constants()
    intervals = [(F(0), F(153, 200)), (F(153, 200), inner),
                 (outer, F(11, 10)), (F(11, 10), F(2))]
    result = [certify(*bounds) for bounds in intervals]
    print("radial leaves", sum(n for n, _ in result), "depth", max(d for _, d in result))
    print("deficit at least 403/1000 times min(W, volume / 500)")


if __name__ == "__main__":
    run()
