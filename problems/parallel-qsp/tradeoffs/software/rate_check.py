"""Rational enclosures for the Chebyshev pairing rate. No floating point.

Intervals use outward rounding to a fixed denominator. See the paper for the
three integrals and the proof of the midpoint remainder bound.
"""
from fractions import Fraction as Q
from math import factorial, isqrt
from check import insist
from confidence import pi_approximation

S = 10**21


def low(x):
    return Q((S*x)//1, S)


def high(x):
    return -low(-x)


def root_floor(x):
    insist(x >= 0, "square root")
    return Q(isqrt((x*(S*S))//1), S)


def log_approx(x):
    """Absolute error < 1e-15 by a series for twice artanh."""
    t = (x-1)/(x+1)
    d = (S*t)//1
    insist(max(abs(d), abs(S*t)) <= 3*S//4, "log range")
    power, answer = d, 0
    for i in range(76):
        answer += power//(2*i+1)
        power = power*d*d//(S*S)
    return Q(2*answer, S)


def convert(x):
    return x if isinstance(x, Interval) else Interval(x)


class Interval:
    def __init__(self, a, b=None):
        self.a, self.b = low(Q(a)), high(Q(a if b is None else b))
        insist(self.a <= self.b, "reversed interval")

    def __add__(self, y):
        y = convert(y)
        return Interval(self.a+y.a, self.b+y.b)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.b, -self.a)

    def __sub__(self, y):
        return self+(-convert(y))

    def __rsub__(self, y):
        return -self+y

    def __mul__(self, y):
        y = convert(y)
        lo, hi = self.a, self.b
        z = (lo*y.a, lo*y.b, hi*y.a, hi*y.b)
        return Interval(min(z), max(z))

    __rmul__ = __mul__

    def inv(self):
        insist(self.a > 0, "positive divisor")
        return Interval(1/self.b, 1/self.a)

    def __truediv__(self, y):
        return self*convert(y).inv()

    def __rtruediv__(self, y):
        return self.inv()*y

    def root(self):
        return Interval(root_floor(self.a), root_floor(self.b)+Q(1, S))

    def log(self):
        e = Q(1, 10**15)
        return Interval(log_approx(self.a)-e, log_approx(self.b)+e)

    def exp(self):
        insist(0 <= self.a <= self.b <= 2, "exp range")
        a = sum(self.a**i/factorial(i) for i in range(31))
        b = sum(self.b**i/factorial(i) for i in range(31))+Q(2**32, factorial(31))
        return Interval(a, b)


def enclose(n=128):
    # At step i the scaled odd power has error at most (3i+1)/S.
    # Replacing t by floor(St)/S costs (2i+1)/S, and each power update
    # costs at most 1/S. There is also one floor during each division.
    tail = 2*Q(3, 4)**153/(1-Q(3, 4)**2)
    insist(tail+Q(2*sum(3*i+2 for i in range(76)), S) < Q(1, 10**15), "log error")
    pi = Interval(pi_approximation())+Interval("-1e-15", "1e-15")
    sqrt2 = Interval(2).root()
    c, r = sqrt2/2, 3-2*sqrt2

    def B(a):
        return c-r*(a-c)

    def T(a):
        return (1+2*a)/(1+2*a+2*a*a)

    def L(a):
        return (a/(a+1)).log()

    def U(a):
        return ((1+a)/(1-a)).log()/2

    def equation(a):
        t, b = T(a), B(a)
        insist(0 < t.a <= t.b < b.a <= b.b < 1, "cutoff range")
        return a-t*b-((1-t*t)*(1-b*b)).root()

    # The mass equation is arccos a = arcsin B(a) - arcsin T(a).
    a = Interval("0.997359882257043", "0.997359882257045")
    insist(equation(Interval(a.a)).b < 0 < equation(Interval(a.b)).a, "threshold bracket")

    def quad(f, x, y):
        width = y-x
        insist(0 < width.a and width.b < Q(3, 50), "panel width")
        values = sum(f(x+width*Q(2*i+1, 2*n)) for i in range(n))
        err = 300*width.b**3/(24*n*n)
        return width*values/n+Interval(-err, err)

    la = L(a)
    left = quad(lambda y: 2*(L(1-y*y)-la)/(2-y*y).root(), Interval(0), (1-a).root())
    middle = quad(lambda x: (U(x)+la)/(1-x*x).root(), T(a), B(a))
    right = quad(lambda x: (U(x)+L(c+(c-x)/r))/(1-x*x).root(), B(a), c)
    delta = 4*(left+middle+right)/pi
    # Gamma_1 = 4 Catalan / pi. The alternating tail lies in [0,next term].
    count = 2048
    partial = Q(sum(((-1)**j*S)//(2*j+1)**2 for j in range(count)), S)
    gamma = 4*Interval(partial, partial+Q(count, S)+Q(1, (2*count+1)**2))/pi
    return a, delta, gamma.exp(), (gamma-delta).exp()


if __name__ == "__main__":
    values = enclose()
    for label, value in zip(("cutoff", "delta", "linear", "quadratic"), values):
        print(label, value.a, value.b)
    insist(Q("0.008976") < values[1].a <= values[1].b < Q("0.008979"), "gain interval")
    insist(Q("3.18122") < values[3].a <= values[3].b < Q("3.18124"), "quadratic base")
