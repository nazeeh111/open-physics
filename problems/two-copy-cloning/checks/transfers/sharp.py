"""Bracket the least coefficient of tr((I-S)P) in the trace theorem.

Only rational arithmetic and integer square roots are needed. Recheck the
fixed comparisons in parameters.py separately or run this script directly.
"""

import argparse
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from parameters import coefficients, require, verify


class Box:
    """Small closed intervals with exact rational endpoints."""

    def __init__(self, a, b=None):
        self.lo = Q(a)
        self.hi = self.lo if b is None else Q(b)
        require(self.lo <= self.hi, "reversed interval")

    @classmethod
    def of(cls, x):
        return x if isinstance(x, cls) else cls(x)

    def __add__(self, other):
        y = self.of(other)
        return Box(self.lo+y.lo, self.hi+y.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-self.of(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        y = self.of(other)
        values = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return Box(min(values), max(values))

    __rmul__ = __mul__

    def __truediv__(self, other):
        y = self.of(other)
        require(y.lo > 0, "denominator must be strictly positive")
        return self*Box(1/y.hi, 1/y.lo)

    def __rtruediv__(self, other):
        return self.of(other)/self

    def root(self, scale):
        require(self.lo > 0, "square root")
        def lower(x):
            return isqrt(x.numerator*scale*scale//x.denominator)
        return Box(Q(lower(self.lo), scale), Q(1+lower(self.hi), scale))


W = Q(".211")
V = Q("1.58")
LIMIT = Q(".967")


def data(digits):
    scale = 10**digits
    a, b = 5*scale, 6*scale
    while b-a > 1:
        m = (a+b)//2
        if m**3-2*m*m*scale-17*m*scale**2+2*scale**3 < 0:
            a = m
        else:
            b = m
    v = Box(Q(a, 2*scale)-1, Q(b, 2*scale)-1)
    nu = (1+V)*v/(1+v)
    return scale, nu


def fixed():
    verify()
    u, g = Q(".64546"), Q(".95306")
    a, b = Q("1.58712"), Q("1.58713")
    l = Q(".975")
    require((g*(W+b/4)/(u+b/4))**2 < LIMIT*W*(1+4*W/b), "derivative")
    require(Q(".378")**2+Q(".09")**2*b/W < LIMIT*W, "shorter interval")
    def poly(z):
        return ((u-W)*(Q("1.0045")*z*z*(1-z)**2+u*z*z-LIMIT*W/a)
                -((g-Q(".378"))*z-Q(".09"))**2)
    row = coefficients(poly, Q(1, 2), Q(3, 4), 4)
    require(min(row) > Q(".00074"), "new quartic signs")
    require(Q(".48")**2 < LIMIT*W*(1+W/b) and
            l*W*(1+W/(a*Q(".75")**2)) < Q(".505")**2, "root range")
    require(Q(".505") < min(Q(".95305")-Q(".64548")+W, W+a*Q(".75")**2),
            "last branch and interior minimum")
    c = l*W/a
    require(2*Q("1.0045") - 6*c/Q(".75")**4*(1-W/Q(".505")) -
            2*(c*W)**2/(Q(".48")**3*Q(".75")**6) > Q(".4"), "convexity")
    require(-Q(".5")*Q("1.0045")+2*c/Q(".75")**3*(1-W/Q(".505")) < 0,
            "left endpoint derivative")
    for lam, direction in [(Q(".96730059"), -1), (Q(".96730060"), 1)]:
        val, slope = evaluate(lam, Q(".90062"), data(18))
        gap = val.lo-Q(5, 4)*max(abs(slope.lo), abs(slope.hi))**2
        if direction < 0:
            require(val.hi < -Q(1, 10**9), "negative trial")
        else:
            require(gap > Q(2, 10**9), "uniform positive trial")


def evaluate(lam, z, constants):
    scale, nu = constants
    c = lam*W/nu
    a = (lam*W*(1+W/(nu*z*z))).root(scale)
    val = 2*a-W-nu/(1+V)+nu/V*(1-z)**2-c/z**2
    slope = 2*(nu/V)*(z-1)+(2*c/z**3)*(1-W/a)
    return val, slope


def decide(lam, constants, cap):
    left, right = Q(3, 4), Q(1)
    for _ in range(cap):
        z = (left+right)/2
        val, slope = evaluate(lam, z, constants)
        if val.hi < 0:
            return -1
        if val.lo > Q(5, 4)*max(abs(slope.lo), abs(slope.hi))**2:
            return 1
        if slope.lo > 0:
            right = z
        elif slope.hi < 0:
            left = z
        else:
            break
    return 0


def bracket(digits):
    """A non-decision at a single trial is harmless. Try two distinct points."""
    require(type(digits) is int and digits >= 1, "digits must be positive")
    a, b = Q(".96730059"), Q(".96730060")
    places = digits+12
    constants = data(places)
    while (b-a)*10**(digits+1) > 1:
        x, y = (2*a+b)/3, (a+2*b)/3
        direction = decide(x, constants, 4*places)
        if direction:
            if direction > 0:
                b = x
            else:
                a = x
            continue
        direction = decide(y, constants, 4*places)
        if direction > 0:
            b = y
        elif direction < 0:
            a = y
        else:
            places *= 2
            constants = data(places)
    return a, b


def display(low, high, digits):
    """Round outwards. Use one extra decimal place at a crossed grid line."""
    for places in (digits, digits+1):
        n = 10**places
        a, b = low*n//1, -((-high*n)//1)
        if (b-a)*10**digits <= n:
            def render(i):
                whole, part = divmod(i, n)
                return str(whole)+"."+str(part).zfill(places)
            return render(a), render(b)
    raise ArithmeticError("internal bracket too wide")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--digits", type=int, default=12,
                     help="certify width at most 10 to the negative of this value")
    opts = cli.parse_args()
    if opts.digits < 1:
        cli.error("digits must be positive")
    fixed()
    low, high = bracket(opts.digits)
    left, right = display(low, high, opts.digits)
    print("Sharp trace coefficient at w = 0.211")
    print(left, "< lambda* <", right)
