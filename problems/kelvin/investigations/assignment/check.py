"""Exact scalar checks for assignment.tex. Python 3.10+ and standard library only.

The first part adapts the interval arithmetic in ../invariants/radial.py.
No data, other scripts or floating-point functions are used.
"""
from fractions import Fraction as F
from functools import cache
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")

S = 10**32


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
    js = [j0, j1, j2]
    for degree in range(3, 8):
        js.append(js[-2] - (2*degree-1)*js[-1]/(2*a*r))
    return B, js, zl


# Cauchy weight, threshold, inner price and resolvent
LAM = F(".156")
RATE = F(".618")
THETA = 2*LAM/(2-RATE)
C = F("6.12")
PEN = F(".06")
END = F(".006")
LIN = F(".76")
QUAD = F(3)
STOP = F(".30")
OUTER = F(".65")
B1, ev, _ = radial(F(1))
weights = {j: number(LAM)/(LAM-ev[j]) for j in range(2, 8)}
tail = weights[7]


def ok(v):
    assert v.l >= 0, (v.l, v.h)


def price(r):
    """Extra candidate for the weight inside the unit ball."""
    v = min(STOP, max(0, 1-r))
    return v*(LIN+QUAD*v)


def estimate(base, bands):
    # Base squared Hilbert norm and degree-by-degree squared projections.
    return tail*base + sum((weights[j]-tail)*bands[j] for j in range(2, 7))


def constants():
    assert RATE > 2*C*C*END
    for j in range(7):
        assert ev[j].l > ev[j+1].h > 0
    assert ev[2].h < LAM*S
    ok(27**2-weights[2]*2*a*k)
    ok(2*B1-(1-(3*sigma-2*sigma*sigma.sq())/pi.sqrt())-2*PEN)
    ok(number(PEN*(2-RATE))-END*ev[0]/PEN)
    # Far exterior, r >= 2.
    m = k*heat(1)[0]/(8*a)
    far = estimate(k+ev[0], {j: (2*j+1)*m.sq()/ev[j] for j in range(2, 7)})
    ok(C*C*(B1-radial(F(2))[0]).sq()-far)
    # Near one take the transfer factor one. Bound first derivatives by Taylor.
    radius = F(".0001")
    deriv = [None] + [2*a*(ev[j-1]-ev[j])-(j+1)*ev[j] for j in range(1, 7)]
    second = k*a*number(12).sqrt()
    low = ev[1]-number(F(deriv[1].maximum(), S))*radius-second*radius**2/2
    high = {j: number(F(deriv[j].maximum(), S))+second*radius for j in range(2, 7)}
    ok(low-THETA*(1+radius)**2)
    ok(3*low-OUTER)
    ok(6*low-(6*LAM+RATE*(LIN+QUAD*radius)))
    near = estimate(2*a*k, {j: (2*j+1)*high[j].sq()/ev[j] for j in range(2, 7)})
    ok(C*C*(3*low).sq()-near)
    # Interaction per volume for balls of mass v in [.975,1].
    assert F(".99")**3 < F(".975")
    ok(number(END)-(radial(F(".99"))[0]-B1+PEN)/40)
    mass = number(0)
    for j in range(40, 120):
        r, q = F(j, 100), F(j+1, 100)
        mass += k*heat(q)[0]*(q**3-r**3)*(r/4)*(1-q**2/(4*F(".99")**2))
    ok(mass-F(".11"))
    assert F(".11")*F(".025") > RATE*END-C*C*END**2
    print("Radial eigenvalues 0..7 x 10^10 down", *(w.l*10**10//S for w in ev))


optimal = tail*(k-ev[0]-3*ev[1])+sum((weights[j]-tail)*(2*j+1)*ev[j] for j in range(2,7))


def radial_box(lo, hi, cum, depth=0):
    """Prove the two pointwise transfer estimates on a closed interval."""
    assert depth < 34, (lo, hi)
    mid = (lo+hi)/2
    # Traverse from r=1 outward on each side. cum is the exact integral
    # of b in the radial mass variable so far. For this box use b <= 1.
    distance = cum+hi**3-lo**3
    if hi < 1:
        A = radial(hi)[0]-B1
        slope = True
    else:
        A = B1-radial(lo)[0]
        slope = hi > F("1.1") or A.l >= number(OUTER*(hi-1)).h
    assert A.l > 0
    # Both constraints are increasing in the selected weight.
    g = min(S, (A/(THETA*distance)).l,
            ((A-RATE*price(lo)/2)/(LAM*distance)).l)
    if g >= 0 and slope:
        assert THETA*distance*g <= A.l
        assert 2*LAM*distance*g + RATE*price(lo)*S <= 2*A.l
        _, J, Z = radial(mid)
        # Cap by the minimizer of the quadratic upper bound at mid.
        inner = tail*(k*Z-J[0]-3*J[1])+sum((weights[j]-tail)*(2*j+1)*J[j] for j in range(2,7))
        g = min(g, max(0,(inner/optimal).l))
        G = I(g, g)
        variance = (k-2*J[0]+ev[0]-3*J[1].sq()/ev[1]
                    -2*G*(k*Z-J[0]-3*J[1])+G.sq()*(k-ev[0]-3*ev[1]))
        bands = {j:(2*j+1)*(J[j]-G*ev[j]).sq()/ev[j] for j in range(2, 7)}
        squared = estimate(variance, bands)
        rhs = A*C-27*(hi-lo)/2
        if rhs.l > 0 and squared.h <= rhs.sq().l:
            return 1, depth, cum+(hi**3-lo**3)*F(g,S)
    pieces = [(lo,mid), (mid,hi)]
    if hi < 1:
        pieces.reverse()
    n,d,cum = radial_box(*pieces[0],cum,depth+1)
    m,e,cum = radial_box(*pieces[1],cum,depth+1)
    return n+m, max(d, e), cum


def radial_proof():
    constants()
    inner = F(".9999")
    outer = F("1.0001")
    n,d,_=radial_box(F(0),inner,1-inner**3)
    m,e,cum=radial_box(outer,F("1.1"),outer**3-1)
    j,z,_=radial_box(F("1.1"),F(2),cum)
    print("Radial intervals", n+m+j, "maximum depth", max(d, e, z), flush=True)

# The polynomial seeds specify exact tests. For each row Q(x)=(1+x)^e P(x)^2,
# where the tuple contains P in ascending powers. No root finding is used.
SEEDS = [
    (1, (4600, 76401, 100000)),
    (1, (1916, 70044, 100000)),
    (1, (0, 65465, 100000)),
    (0, (-2555, 47286, 147105, 100000)),
    (0, (-4167, 35591, 135237, 100000)),
    (0, (-5257, 27525, 127016, 100000)),
    (0, (-6034, 21675, 121026, 100000)),
    (0, (-6609, 17264, 116492, 100000)),
    (1, (-6513, 8460, 102747, 100000)),
    (1, (-6427, 2343, 93140, 100000)),
    (1, (-6351, -2120, 86089, 100000)),
]

# Index j of the level t=j/2000, separation in units of 1e-4,
# final layer in units of 1e-6, guaranteed assignment price in units of 1e-7.
ROWS = [
    (1, 17381, 145, 712),
    (2, 16734, 257, 1240),
    (3, 16285, 351, 1667),
    (4, 15931, 432, 2029),
    (5, 15634, 503, 2333),
    (6, 15375, 565, 2585),
    (7, 15145, 617, 2793),
    (8, 14936, 665, 2965),
    (9, 14744, 707, 3106),
    (10, 14567, 741, 3223),
    (11, 14401, 774, 3324),
    (12, 14245, 799, 3398),
]


def multiply(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return out


def legendre(poly):
    basis = [[F(1)], [F(0), F(1)]]
    for j in range(1, len(poly)-1):
        col = [F(0)] + [(2*j+1)*u/(j+1) for u in basis[-1]]
        for i, v in enumerate(basis[-2]):
            col[i] -= j*v/(j+1)
        basis.append(col)
    rem = list(map(F, poly))
    ans = [None]*len(rem)
    for j in range(len(poly)-1, -1, -1):
        ans[j] = rem[j]/basis[j][j]
        for i, v in enumerate(basis[j]):
            rem[i] -= ans[j]*v
    assert all(x == 0 for x in rem)
    return ans


def polynomials():
    from math import comb
    bank = []
    for e, co in SEEDS:
        Q = multiply(multiply(co, co), [1, e] if e else [1])
        # All coefficients after translation to .55 are nonnegative.
        r = F(".55")
        for i in range(len(Q)):
            assert sum(comb(j,i)*Q[j]*r**(j-i) for j in range(i,len(Q))) >= 0
        A = legendre([0]+Q)
        B = legendre(Q+[0])
        # Largest allowable threshold from the nonconstant coefficients.
        assert min(B) >= 0 and min(A) > 0
        upper = min(a/b for a,b in zip(A[1:],B[1:]) if b)
        bank.append((Q,A[0],B[0],sum(Q),upper))
    return bank


def upper_sqrt(x):
    m = 10**10
    return F(1+isqrt(x.numerator*m*m//x.denominator), m)


def bound_fraction(a, b, d, bank):
    """Upper bound for the fraction of directions in the given band."""
    X, Y = 1-a, 1+b
    assert d/2 < X < Y
    v = 1-d*d/(8*X*X)
    # The larger coordinate interval in the mixed corner is [d/2,Y].
    mixed = max((X*X+Y*Y-d*d/4)/(2*X*Y),Y/d)
    u = max(1-d*d/(8*Y*Y),Y/d)
    assert X/d <= v and F(".55") <= v <= mixed <= u <= 1
    c2 = max(2*(mixed-v),u-v)
    bound = F(1)
    for Q, A, B, P1, limit in bank:
        val = A-v*B
        if v > limit or val <= 0:
            continue
        cost = (1-v)*P1/val * (a+b)/(2*Y)
        if cost >= bound:
            continue
        at = 0
        for coef in reversed(Q):
            at = at*u+coef
        if c2*at <= val:
            bound = cost
    return bound


def separation(l):
    """One half of the lens lower bound when d=2(1-l)."""
    assert 0 < l <= STOP
    return F(3, 2)*(LIN*l**3/6+(QUAD-LIN)*l**4/12-QUAD*l**5/20)


def assignment(bank, row):
    j, sep, last, reserve = row
    d, end = F(sep,10**4), F(last,10**6)
    t, lam = F(j,2000), F(reserve,10**7)
    tau = t-lam
    assert separation(1-d/2) > t and 0 < tau < OUTER/10
    excess = 3*tau**2/(2*OUTER)+tau**3/OUTER**2+tau**4/(4*OUTER**3)
    # (1-x)^2 (LIN + QUAD*x) >= LIN for 0 <= x <= .03.
    assert QUAD*(1-F(".06")) > 2*LIN and F(".03") <= STOP
    N = 500
    total = F(0)
    for index in range(1, N+1):
        y = end*index/N
        a = upper_sqrt(2*y/(3*LIN))
        b = (upper_sqrt(1+4*(y+excess)/(3*tau))-1)/2
        assert 0 < a < F(".03") and 0 < b < F(".2")
        upper = bound_fraction(a,b,d,bank)
        # Round this nonnegative layer contribution down before summing.
        total += F(((1-upper)*10**12)//1,10**12)
    score = total*end/N
    print(j, sep, last, reserve, score*10**10//1,flush=True)
    assert score > lam, (j,score,lam)
    return t,lam


def combined():
    bank = polynomials()
    times = [F(0)]
    positive = []
    print("level  separation  cutoff  reserve  integral x 10^10 down", flush=True)
    for j,row in enumerate(ROWS,1):
        assert row[0]==j
        t,lam = assignment(bank,row)
        times.append(t)
        positive.append(lam)
    assert times[-1] == END
    slopes = [RATE-C*C*(u+v) for u,v in zip(times, times[1:])] + [F(0)]
    assert all(u > v for u,v in zip(slopes,slopes[1:]))
    total = sum((u-v)*a for u,v,a in zip(slopes,slopes[1:],positive))
    factor = F("7.168869")
    ok(8*(4*pi/3).sq()-(F(".318")*factor)**6)
    gain = total*factor*F(".68")
    base = F("5.111225676158")
    print("Mean interaction deficit x 10^12 down", total*10**12//1)
    print("Area gain x 10^12 down",gain*10**12//1)
    print("With the residual comparison x 10^12 down",(base+gain)*10**12//1)
    assert base+gain > F("5.11201")


if __name__ == "__main__":
    radial_proof()
    combined()
