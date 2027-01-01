"""Independent rational challenge to the fixed-partition Chebyshev construction.

The cosine calls only seed sign brackets. Every proof comparison is integer,
including those at nonreal arguments of degrees up to 64064. The rows test the explicit ellipse
points and compare every marked distance. They do not enclose the global
lemniscate maxima. Python standard library, no imports from the paper.
"""
from fractions import Fraction as F
from math import isqrt, cos, pi

D = 10**68


def require(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def ceildiv(a, b):
    return -((-a)//b)


class Box:
    """Closed rational interval in units of 1/D."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        require(type(lo) is int and type(hi) is int and lo <= hi, "bad bounds")
        self.lo = lo
        self.hi = hi

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, obj):
        x = box(obj)
        return Box(self.lo + x.lo, self.hi + x.hi)

    __radd__ = __add__

    def __sub__(self, obj):
        return self + (-box(obj))

    def __rsub__(self, obj):
        return (-self) + obj

    def __mul__(self, obj):
        x = box(obj)
        p = [u*v for u in (self.lo, self.hi) for v in (x.lo, x.hi)]
        return Box(min(p)//D, ceildiv(max(p), D))

    __rmul__ = __mul__

    def __truediv__(self, n):
        require(type(n) is int and n > 0, "division")
        return Box(self.lo//n, ceildiv(self.hi, n))

    def sqrt(self):
        require(self.lo >= 0, "sqrt")
        return Box(isqrt(self.lo*D), isqrt(self.hi*D) + 1)


def box(t):
    if isinstance(t, Box):
        return t
    q = F(t)*D
    return Box(q.numerator//q.denominator, ceildiv(q.numerator, q.denominator))


def evaluate(n, x, y):
    """Enclose |T_n(x+iy)|^2 by the binary recursion on consecutive degrees."""
    a, b = box(1), box(0)
    c, e = x, y
    for bit in format(n, "b"):
        mid = (2*(a*c-b*e)-x, 2*(a*e+b*c)-y)
        if bit == "0":
            c, e = mid
            a, b = 2*(a*a-b*b)-1, 4*(a*b)
        else:
            a, b = mid
            c, e = 2*(c*c-e*e)-1, 4*(c*e)
    return a*a + b*b


def sign(n, x):
    """Sign at x/D using D^j T_j(x/D)."""
    a, b = 1, x
    for _ in range(1, n):
        a, b = b, 2*x*b - D*D*a
    return (b > 0) - (b < 0)


def marked(k):
    ans = []
    for j in range(k):
        # Round only a starting guess, checked by exact sign changes.
        z = round(cos((2*j+1)*pi/(2*k))*10**13)
        l, r = [(z+i)*(D//10**13) for i in (-10,10)]
        u = sign(k, l)
        require(u != 0 and sign(k, r) == -u, "bracket")
        while r-l > 1:
            p = (l+r)//2
            sig = sign(k,p)
            if sig == 0:
                l = r = p
            elif sig == u:
                l = p
            else:
                r = p
        a = Box(l,r)
        require(-D < l and r < D, "inside")
        require(not ans or r < ans[-1].lo, "distinct roots")
        ans.append(a)
    # k disjoint certified root boxes of a degree-k polynomial are exhaustive.
    return ans


def ellipse(d):
    # c = 2 atanh(sqrt(2)-1), 120 positive terms.
    x = box(2).sqrt()-1
    require(0 < x.lo and x.hi < D//2, "atanh argument")
    v = x
    c = box(0)
    for j in range(120):
        c += 2*v/(2*j+1)
        v = v*x*x
    # 2 (1/2)^241 / [241 (1-1/4)] < 10^-68.
    require(8*D < 3*241*2**241, "log remainder")
    c += Box(0,1)
    require(c.lo > 881*D//1000 and c.hi < 882*D//1000, "log interval")
    t = c/d
    require(0 < t.lo and t.hi <= D//1000, "ellipse angle")
    cs, sn, v = box(1), box(0), box(1)
    for j in range(1,29):
        v = (v*t)/j
        if j%2:
            sn += v
        else:
            cs += v
    require(2*D < 1000**29, "hyperbolic series remainder")
    return c, cs + Box(0,1), sn + Box(0,1)


def run(k,m):
    require(k >= 2 and m >= 1001 and m%2 == 1, "parameters")
    d = k*m
    c, cs, sn = ellipse(d)
    points = marked(k)
    last = None
    largest_width = 0
    for a in points:
        s = (1-a*a).sqrt()
        require(k*s.lo >= D, "sine")
        w = 4*s/d
        require((a-w).lo > -D and (a+w).hi < D, "projection interval")
        require(last is None or (a+w).hi < last, "overlap")
        last = (a-w).lo
        x, y = a*cs, s*sn
        # Direct complex Chebyshev evaluation, without using its trig identity.
        normsq = evaluate(d, x, y)
        require(normsq.lo <= D <= normsq.hi, "unit level")
        largest_width = max(largest_width, normsq.hi-normsq.lo)
        # Radial and height bounds at the complex test.
        rad = (x-a)*(x-a)+y*y
        band = (s*c*box(1+F(1,m*m)))/d
        require(rad.hi <= (band*band).lo and rad.lo > 0, "complex radius")
        require(y.hi < (4*box(1)/d).lo and y.lo > 0, "height")
        for ai in points:
            increase = (x-ai)*(x-ai) + y*y - (a-ai)*(a-ai)
            require(increase.lo > 0, "distance to marked root")
        # The local and remote coefficients are upper bounds only.
        realbound = F(1,1-F(8,m))
        require(F(c.hi,D)*(1+F(1,m*m))*realbound < F(89,100), "real ratio")
        require(F(s.hi,k*D)*(1+2*F(s.hi,d*D))**(k-1) < 1, "remote ratio")
    require(10**30*largest_width < D, "loss of precision")
    print(k, m, d, "width numerator", largest_width, flush=True)
    return len(points), largest_width


def main():
    m = 1001
    p = 1 - F(5,m)
    b = 1 - F(9,2*m)
    require(F(882,1000)*(1+F(1,m*m))/(1-F(8,m)) < F(89,100), "uniform .89")
    require(1-F(8,m)-F(4,m*m) > b*b and b-F(16,6*m*m*b) > p, "inverse")
    require((1-F(1,24*m*m))**-2+F(1,m*m)<(1+F(1,m*m))**2, "radius")
    gamma = F(882,1000)
    require(gamma+gamma**3/6+gamma**5/120+gamma**7/5040>1, "sinh")
    print("k m d width of |T_d|^2 in units 10^-68")
    output = [run(k,1001) for k in [2,3,4,7,16,32,64]]+[run(5,3001)]
    print("Certified ellipse tests",sum(row[0] for row in output))
    print("Largest enclosure numerator",max(row[1] for row in output))


if __name__ == "__main__":
    main()
