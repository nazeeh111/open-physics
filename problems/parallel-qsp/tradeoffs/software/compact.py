"""Dyadic norm certificates and filter compilation for large products.

Only proposals use trigonometric probes. The verifier handles the original
polynomial, its dyadic approximation, the error allowance and the cosine
or Bernstein bound without importing this module.
"""
from fractions import Fraction as Q
from math import cos, pi, prod
from poly import (add, common, evaluate, from_cheb, mul, norm, require,
                  scale, sqrt_bounds, sub, to_cheb, trim)
from check import center_data, enclosure


def exponent(x):
    return abs(x.numerator).bit_length()-x.denominator.bit_length()


def witness(p, bits=26):
    """Propose a small-coefficient enclosure with an explicit rounding scale."""
    a, den = common(p)
    n = len(a)
    # In degree n−1 the power coefficients are <= 3^n times the norm
    # by the Chebyshev coefficient bound and the T_j recurrence.
    shift = max(abs(v) for v in a).bit_length()-den.bit_length()-2*n-bits-10
    if abs(shift) > 131072:
        return norm(p, bits)[2:]
    step = Q(2)**shift
    m = trim(v*step.denominator//(den*step.numerator) for v in a)
    c = to_cheb(m)
    high = sum(map(abs, c))
    tests = [Q(1), Q(-1), Q(0)]
    # Try extrema of the largest nonconstant terms. The probes only
    # lower-bound the norm, even if their floating-point computation errs.
    for j in sorted(range(1, len(c)), key=lambda k: -abs(c[k]))[:2]:
        if c[j]:
            for i in range(1, min(j, 3)):
                tests.append(Q(round(cos(pi*i/j)*(1 << 42)), 1 << 42))
    for x in tests:
        if high <= abs(evaluate(m, x))*(1+Q(1, 1 << (bits+2))):
            return [x, dict(shift=shift, hull="cosine")]
    _, _, x, tree = norm(m, bits+2)
    return [x, dict(shift=shift, hull=tree)]


def group(points, row, bits):
    p, radius = center_data(points, row)
    proof = witness(p, bits)
    low, high = enclosure(p, proof)
    return max(0, low-radius), high+radius, proof


def centered(points, row):
    """Clear the dyadic scale of each linear factor before multiplying."""
    re, im, den = [1], [0], 1
    for i in row:
        x, y, _ = points[i]
        d = max(x.denominator, y.denominator)
        a, b = int(d*x), int(d*y)
        re, im = add(mul(re, [-a, d]), scale(im, b)), sub(mul(im, [-a, d]), scale(re, b))
        den *= d
    return to_cheb(re), to_cheb(im), den


def filters(p, points, rows, upper):
    """Reuse certified group bounds to scale independently checked filters."""
    units = []
    for row in rows:
        cap = upper(row)
        require(cap > 0, "missing scale")
        precision = 56+max(0, -exponent(cap)//2)
        units.append(sqrt_bounds(cap, precision)[1]*(1+Q(1, 1 << 30)))
    price = p[-1]*prod(u*u for u in units)
    data = [centered(points, row) for row in rows]
    for safety in (0, 72):
        res = 1 << (88+max(0, exponent(price))+safety)
        factors = []
        value = [1]
        for (re, im, den), unit in zip(data, units):
            def dyadic(series):
                return from_cheb([Q(round(v*res/(den*unit)), res) for v in series])
            a, b = dyadic(re), dyadic(im)
            mag = add(mul(a, a), mul(b, b))
            cert = witness(mag, 36)
            require(enclosure(mag, cert)[1] <= 1, "compiled filter exceeds unit norm")
            factors.append(dict(real=a, imag=b, witness=cert))
            value = mul(value, mag)
        residual = sum(abs(v) for v in to_cheb(sub(p, scale(value, price))))
        if residual <= Q(1, 1 << 44):
            return dict(factors=factors, amplitude=price, tolerance=Q(1, 1 << 44))
    raise ArithmeticError("increase --root-bits for the certified implementation")
