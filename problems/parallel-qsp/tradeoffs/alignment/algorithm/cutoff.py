"""Exact dyadic threshold selection, also for compressed multiplicities."""
from fractions import Fraction as Q
from math import gcd

from bounds import Arithmetic, larger


def equality(values, shift):
    """Cancel powers of two and opposite odd bases by gcds until coprime."""
    powers = {}

    def add(base, count):
        if base == 1 or not count:
            return
        powers[base] = powers.get(base, 0)+count
        if not powers[base]:
            del powers[base]

    for value, count in values:
        for n, c in [(value.numerator, count), (value.denominator, -count)]:
            zeros = (n & -n).bit_length()-1
            shift += zeros*c
            add(n >> zeros, c)
    if shift:
        return False
    while powers:
        pos = [b for b in powers if powers[b] > 0]
        neg = [b for b in powers if powers[b] < 0]
        pair = next(((a, b, g) for a in pos for b in neg if (g := gcd(a, b)) > 1), None)
        if pair is None:
            return False
        a, b, g = pair
        i, j = powers.pop(a), powers.pop(b)
        add(a//g, i)
        add(b//g, j)
        add(g, i+j)
    return True


def at_least(values, shift):
    """Test 2^shift times the rational product against one, including ties."""
    size = sum(c for _, c in values).bit_length()+50
    first = True
    while True:
        arith = Arithmetic(size)
        lower, upper = [], []
        for up, destination in [(False, lower), (True, upper)]:
            a, e = arith.product(((x.numerator, c) for x, c in values), up)
            destination.extend([(a, e+shift),
                                arith.product(((x.denominator, c) for x, c in values), up)])
        if not larger(upper[1], lower[0]):
            return True
        if larger(lower[1], upper[0]):
            return False
        if first and equality(values, shift):
            return True
        first = False
        size *= 2


def threshold(total, k, weights, sites):
    """Try the largest admissible integer first. Zero denotes a fallback."""
    for t in range((total//k).bit_length()-1, 5, -1):
        budget = total//(1 << t)-k
        cap = Q(1, 1 << (2*t))
        for side in (-1, 1):
            values = [(max(c, cap), count)
                      for (c, sign, _), (_, _, count) in zip(weights, sites) if sign == side]
            if sum(c for _, c in values) <= budget or at_least(values, 2*t*budget):
                return t
    return 0
