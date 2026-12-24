"""Rational checks for the two convexity estimates in the loss lemma.

The arguments of the scalar functions are squared radii. Only
integers are used in the enclosures for f, followed by rational
arithmetic on the boxes. No precomputed interval file is needed.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import isqrt


DEN = 2**120
C = F(79, 100)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def up(n, d):
    return -((-n)//d)


def near_zero(a, b):
    # Series for f(s), 0 <= a/DEN <= s <= b/DEN <= 1/4.
    require(0 <= a <= b and 4*b <= DEN, "inner interval")
    n = 64
    # Bound the tail after all 64 powers, in units of 1/DEN.
    lo, hi = 0, 0
    for j in reversed(range(n)):
        lo = DEN//(2*j+1) + a*lo//DEN
        hi = up(DEN, 2*j+1) + up(b*hi, DEN)
    require(4*DEN <= 3*4**n, "tail")
    return lo, hi+1


def f_bounds(s):
    require(0 <= s < 1, "squared radius")
    a = (s*DEN)//1
    b = -((-s*DEN)//1)
    scales = []
    while 4*b > DEN:
        require(b < DEN and len(scales) < 10, "halving step")
        c = DEN + isqrt((DEN-b)*DEN)
        d = DEN + isqrt((DEN-a)*DEN) + 1
        scales.append((c,d))
        a, b = a*DEN**2//(d*d), up(b*DEN**2, c*c)
    l, h = near_zero(a,b)
    for c,d in reversed(scales):
        l, h = 2*l*DEN//d, up(2*h*DEN,c)
    require(l <= h <= l+2**32, "enclosure width")
    return F(l,DEN), F(h,DEN)


@cache
def values(s):
    if s == 0:
        x = (F(1),F(1,3),F(2,5))
        return x,x
    if s == 1:
        # Neither f nor the value R_0 is used at the endpoint.
        x = (None,F(1,2),F(1,2))
        return x,x
    l,h = f_bounds(s)
    a,b = ((1-(1-s)*v)/(2*s) for v in (h,l))
    c,d = ((1-3*(1-s)*v)/(2*s) for v in (b,a))
    require(F(1,3) <= a <= b <= F(1,2), "scaled first derivative")
    require(F(2,5) <= c <= d <= F(1,2), "scaled second derivative")
    return (l,a,c),(h,b,d)


def ratio(p,d,e):
    return (1-p)*d+2*p*e


def bound(p,P,b,B):
    s,t = p+(1-p)*b, P+(1-P)*B
    h,d,e = values(s)[0]
    _,D,E = values(t)[1]
    _,f,_ = values(b)[0]
    l,F1,G = values(B)[1]
    x = d*d/ratio(P,d,E)
    X = D*D/ratio(p,D,e)
    y = d*e/ratio(P,d,e)
    a = h-C*values(b)[1][0]-4*P*X
    m = d-C*(1-p)*F1
    n = y-C*(1-p)*G
    S = min((1-b)*m+2*b*n,(1-B)*m+2*B*n)
    if S <= 0:
        return 0
    w = max(abs(x-C*F1),abs(X-C*f))
    j = 4*(1-p)*w*w
    if a*S > B*j:
        return 1
    if B == 1:
        return 0
    def at(z):
        t0,_,e0 = values(z)[0]
        _,d1,_ = values(z)[1]
        return t0-C-4*z*d1**2/ratio(z,d1,e0)
    R = F(3,10000)
    if d >= F(3,8):
        R = max(R,at(s))
    if D <= F(3,8):
        R = max(R,at(t))
    c0 = 4*(1-P)*d**3/(ratio(t,D,E)*ratio(P,D,E))-C*(l-1)/B
    if R*S + min(b*(c0*S-j),B*(c0*S-j)) >= 0:
        return 2
    return 0


def root():
    a = F(484,1000)
    require(values(a)[1][1] < F(3,8), "root lower bound")
    require(a > F(1,3) and 1/((1-a)*(1+3*a)) > C+F(3,10_000),
            "minimum of the axis function")


def fixed_coordinate():
    k = F(107,500)
    def a(i):
        return 0 if i < 0 else F(1,2*i+1)
    def c(j):
        h = lambda i: (a(i+1) if i >= 0 else 0)
        return (2*(1+k*k)*h(j) - 4*k*k*h(j-1) + 2*k*k*h(j-2)
                - (1-k)**2*a(j) - 2*k*(1-k)*a(j-1) - k*k*a(j-2))
    require(c(0)==F(59551,750000) and c(1)==-F(694061,3750000), "initial coefficients")
    require(c(2)>0 and 2*k*k-2*k*(1-k)<0, "positive tail")
    s = F(72,125)
    poly = sum(c(i)*s**i for i in range(11))
    slope = sum(i*c(i)*s**(i-1) for i in range(1,11))
    require(min(slope,poly-s*slope)>F(1,10000), "positive tangent")
    print("One-coordinate bound checked.")


def main():
    root()
    fixed_coordinate()
    count = Counter()
    stack = [(0,0,0)]
    while stack:
        i,j,k = stack.pop()
        u = F(1,2**k)
        v = bound(i*u,(i+1)*u,j*u,(j+1)*u)
        if v:
            count[k,v] += 1
        else:
            require(k < 12,("unresolved",i,j,k))
            for a in range(2):
                for b in range(2):
                    stack.append((2*i+a,2*j+b,k+1))
    print("Depth, direct and refined checks")
    for k in sorted(set(k for k,_ in count)):
        print(k, count[k,1], count[k,2])
    area = sum(F(n,4**k) for (k,v),n in count.items())
    require(area == 1,"unit area")
    print(sum(count.values()), "squares, area", area, flush=True)


if __name__ == '__main__':
    main()
