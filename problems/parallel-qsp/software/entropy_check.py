#!/usr/bin/env python3
"""Check structured entropy filters without a root finder or circuit synthesis code.

Positive integers encode the Taylor comparison and the one-sided Laurent
coefficients of the response after removing alternating signs. Work with
exact rationals, and dyadic lower or upper bounds where specified.
"""
from argparse import ArgumentParser
from decimal import Context, Decimal, ROUND_CEILING
from fractions import Fraction as Q
from math import ceil, comb, factorial, isqrt
from verify import integer, read, require


def positive_power(row, n):
    """One packed integer power. The l1 mass of the output bounds every digit."""
    step = (n*sum(row).bit_length()+7)//8
    x = int.from_bytes(b"".join(v.to_bytes(step, "little") for v in row), "little")
    length = 1+n*(len(row)-1)
    b = (x**n).to_bytes(length*step, "little")
    result = [int.from_bytes(b[j:j+step], "little") for j in range(0, len(b), step)]
    require(sum(result) == sum(row)**n, "inconsistent coefficient mass")
    return result


def low_error(taylor, order, k, c, B):
    """Enclose the target from the binomial and harmonic factors separately."""
    unit = B**k
    low = high = unit
    slow = shigh = c*unit
    bad = 0
    for j in range(order+1):
        l, h = sorted([low*slow, low*shigh, high*slow, high*shigh])[::3]
        bad += max(abs(taylor[j]-l), abs(taylor[j]-h))
        t = 2*j+k-1
        low = low*t//(2*j+2)
        high = -((-high*t)//(2*j+2))
        slow += (-unit)//t
        shigh -= unit//t
    # a_(order+1), and |C - sum_{i=0}^order 1/(2i+k-1)|.
    return Q(bad, unit**2), Q(high, unit), Q(max(abs(slow), abs(shigh)), unit)


def check_band(p, v):
    """Exact lower enclosure of the retained coefficients by restricted walks.

    Expand powers in increasing order. Start with the constant polynomial
    and multiply by (2+z+z^-1)/4 while killing paths outside the band.
    At each order add the full integer mass of that power with its exact
    denominator. The producer instead divides and rounds in Horner order.
    """
    width = len(v)-1
    phi = [1]+[0]*width
    result = [0]*(width+1)
    for j, a in enumerate(p):
        result = [(t << 2)+a*u for t, u in zip(result, phi)] if j else [a]+[0]*width
        phi = [2*(phi[0]+phi[1])]+[x+(y << 1)+z for x, y, z in
                                    zip(phi, phi[1:], phi[2:]+[0])]
    require(all(0 <= x << (2*(len(p)-1)) <= y for x, y in zip(v, result)),
            "retained coefficient exceeds exact comparison")
    return result


def cost(coeffs):
    """Sufficient shot count with the common ideal experiment tolerance."""
    return ceil(73780*coeffs**2)


def price(entries):
    """Outward upper bound on the square-root-weighted proxy."""
    u = 1 << 64
    return (sum(abs(a)*(1+isqrt((1+j)*u**2-1)) for j, a in enumerate(entries))/u)**2


def spectral(v, k, c, B):
    """Power and Chebyshev coefficients with both signs accounted for."""
    vfull = v[:0:-1]+v
    D = (len(v)-1)*2*k
    den = B**(2*k)
    coef = positive_power(vfull, 2*k)
    require(coef == coef[::-1] and len(coef) == 2*D+1, "inconsistent symmetry")
    a = Q(c*sum(coef), den)
    at_one = Q(c*sum((-1)**abs(j-D)*x
                     for j, x in enumerate(coef)), den)
    r1 = Q(c*(v[0]+2*sum((-1)**j*x for j, x in enumerate(v[1:], 1)))**(2*k), den)
    require(at_one == r1 and 0 <= r1 <= a, "endpoint mismatch")
    constant = Q(2*c*coef[D], den)-r1
    require(constant >= 0, "the unary certificate did not prove saturation")
    unary = [constant]+[Q(4*c*x, den) for x in coef[D+1:]]
    require(sum(unary) == 2*a-r1, "unary price")
    # x^(k-1) R on z=e^(i theta), including a free constant offset.
    height = 2*D+k-1
    row = [0]*(2*height+1)
    for j, value in enumerate(coef):
        for t in range(k):
            row[2*(j+t)] += (-1)**abs(j-D)*value*comb(k-1, t)
    require(row == row[::-1] and sum(row)*c == r1*den*2**(k-1), "serial endpoint")
    y = [Q(0)]+[Q(2*c*x, den*2**(k-1)) for x in row[height+1:]]
    serial = sum(map(abs, y))
    return dict(amplitude=a, signed_amplitude=2*a-r1, unrounded_run_ratio=((2*a-r1)/a)**2,
                direct_runs=cost(a), direct_copies=k*cost(a), signed_runs=cost(2*a-r1),
                direct_weighted=(1+D//k)*a*a, unary_weighted_upper=price(unary),
                serial_degree=height, serial_cheb_A=serial,
                serial_cheb_runs=cost(serial), serial_cheb_weighted_upper=price(y))


def verify(doc, expected=None, max_bias=None):
    require(doc["format"] == "pqsp-entropy-1", "wrong entropy format")
    fields = ("threads", "offset", "cutoff", "order", "width", "bits")
    params = tuple(integer(doc[key], 1) for key in fields)
    k, c, r, m, width, bits = params
    require(expected is None or params == tuple(expected), "wrong filter specification")
    require(k in (2, 3) and r >= 2 and width <= m and bits >= 16, "parameter range")
    require((2*m+k+1) >= (k-1)*r*r, "tail maximum need not occur at cutoff")
    B = 1 << bits
    p, v = ([integer(x, 0) for x in doc[key]] for key in ("taylor", "response"))
    require(len(p) == m+1 and len(v) == width+1 and p[0] == B and v[-1] > 0,
            "coefficient count, constant or leading term")
    require(sum(Q(3689, 1000)**i/factorial(i) for i in range(23)) > 40, "log bound")
    check_band(p, v)
    costs = spectral(v, k, c, B)
    taylor = [c*x for x in positive_power(p, 2*k)]
    low, ad, hd = low_error(taylor, m, k, c, B)
    mass = Q(sum(taylor), B**(2*k))
    require(mass >= costs["amplitude"], "negative lost mass")
    delta = Q(1, r)
    u = 1-delta**2
    tail = delta**(k-1)*u**(m+1)*Q(sum(taylor[m+1:]), B**(2*k))
    model = ad*u**(m+1)*(hd*delta**(k-3)+u*delta**(k-5)/(2*m+k+1))
    removed = mass-costs["amplitude"]
    bias = low+tail+model+removed
    if max_bias is not None:
        require(bias <= Q(max_bias), "trace bias bound exceeds budget")
    return dict(zip(fields, params)) | dict(degree=4*k*width, direct_depth=2*width,
        signed_unary_depth=2*k*width, matched_error=low, omitted_power=tail,
        omitted_entropy=model, compression=removed, trace_bias=bias) | costs


def display(x):
    if type(x) is int:
        return str(x)
    require(type(x) is Q, "inexact display input")
    ctx = Context(prec=14, rounding=ROUND_CEILING)
    return str(ctx.divide(Decimal(x.numerator), Decimal(x.denominator)))


def show(result):
    for key, value in result.items():
        print(key, display(value))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("file")
    p.add_argument("--params", type=int, nargs=6, required=True,
                   metavar=("K", "C", "R", "M", "L", "BITS"))
    p.add_argument("--max-bias", required=True, help="rational upper budget")
    a = p.parse_args()
    show(verify(read(a.file), a.params, a.max_bias))
