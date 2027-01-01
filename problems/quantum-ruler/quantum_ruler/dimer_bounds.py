"""Outward rational intervals for thermal dimer calculations."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt

from .geometry import down, up

_UNIT = 10**56
_FINE = 10**96
_N = 144
_DEN = 1 << _N


def floor(x):
    return x.numerator//x.denominator


@lru_cache(maxsize=16384)
def _exp(x):
    # (1+x/2^N)^(2^N) <= e^x <= (1-x/2^N)^(-2^N).
    if abs(x) >= _DEN:
        raise ValueError("temperature is outside the exponential enclosure")
    lo = floor((1+x/_DEN)*_FINE)
    hi = -floor(-_FINE/(1-x/_DEN))
    for _ in range(_N):
        lo = lo*lo//_FINE
        hi = (hi*hi+_FINE-1)//_FINE
    return Q(lo, _FINE), Q(hi, _FINE)


def _root(x, upper):
    if x < 0:
        raise ValueError("square root of a negative interval")
    k = isqrt(x.numerator*_UNIT**2//x.denominator)
    if upper and k*k*x.denominator < x.numerator*_UNIT**2:
        k += 1
    return Q(k, _UNIT)


def iv(x):
    return x if isinstance(x, I) else I(x)


class I:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        lo = Q(lo)
        hi = lo if hi is None else Q(hi)
        if hi < lo:
            raise ValueError("reversed interval")
        self.lo = Q(floor(lo*_UNIT), _UNIT)
        self.hi = -Q(floor(-hi*_UNIT), _UNIT)

    def __add__(self, other):
        o = iv(other)
        return I(self.lo+o.lo, self.hi+o.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self+(-iv(other))

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        o = iv(other)
        v = (self.lo*o.lo, self.lo*o.hi, self.hi*o.lo, self.hi*o.hi)
        return I(min(v), max(v))

    __rmul__ = __mul__

    def __truediv__(self, other):
        o = iv(other)
        if o.lo <= 0 <= o.hi:
            raise ValueError("divisor contains zero")
        v = (self.lo/o.lo, self.lo/o.hi, self.hi/o.lo, self.hi/o.hi)
        return I(min(v), max(v))

    def __rtruediv__(self, other):
        return iv(other)/self

    def __abs__(self):
        return I(max(Q(0), self.lo, -self.hi), max(self.hi, -self.lo))

    def square(self):
        v = abs(self)
        return I(v.lo**2, v.hi**2)

    def sqrt(self):
        return I(_root(self.lo, False), _root(self.hi, True))

    def exp(self):
        return I(_exp(self.lo)[0], _exp(self.hi)[1])

    def sc(self):
        p, q = self.exp(), (-self).exp()
        return (p-q)/2, (p+q)/2

    def display(self, places=10):
        return [down(self.lo, places), up(self.hi, places)]


def minimum(*xs):
    return I(min(x.lo for x in xs), min(x.hi for x in xs))


def maximum(*xs):
    return -minimum(*[-x for x in xs])
