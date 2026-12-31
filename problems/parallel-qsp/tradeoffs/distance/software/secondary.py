#!/usr/bin/env python3
"""Certify the secondary-maximum example using only standard-library integers.

Scale all natural logarithm bounds by 2**384.  The root locations involve
log(2), so we enclose the coefficient c too.  Each stationary polynomial
is affine in c.  Both endpoint polynomials must agree on every sign used
for isolation.  The only floating-looking values printed are decimals
constructed from integers.

Run with python3 -BSO software/secondary.py.  Use --search to also
rediscover the four transition counts for each row by binary search.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm

SCALE = 1 << 384
SHOW = 10**6

# Decimal costs are truncated.  The transfer and the four interval endpoints
# are integers.  Every field below must pass the bounds computed by the reader.
CASES = {
    12: ("8.000000", 4732, "1.414971", 5681, 6957, 5681, 6958),
    20: ("32.000000", 2180454, "1.414219", 2422731, 2769888, 2422731, 2769889),
    44: ("2048.000000", 85357819096013, "1.414213",
         89422477148224, 95286517843032, 89422477148225, 95286517843032),
}


def need(condition, message):
    if not condition:
        raise ArithmeticError(message)


def ceildiv(a, b):
    return -((-a) // b)


def reduced_log(a, b):
    """Enclose SCALE * log(a/b) for 1 <= a/b <= 2."""
    need(0 < b <= a <= 2*b, "logarithm outside the reduced range")
    # log(a/b) = 2 * sum(v**j/j, j odd), where 0 <= v <= 1/3.
    x, y = a-b, a+b
    lo = hi = 0
    left, right = SCALE*x // y, ceildiv(SCALE*x, y)
    j = 1
    while right > 1:
        lo += (2*left) // j
        hi += ceildiv(2*right, j)
        left = left*x*x // (y*y)
        right = ceildiv(right*x*x, y*y)
        j += 2
    # The remaining tail in scaled units is <= 2*right / (j*(1-v**2)).
    return lo, hi + ceildiv(9*right, 4*j)


LN2 = reduced_log(2, 1)


@lru_cache(None)
def log_bounds(x):
    need(x > 0, "nonpositive log argument")
    if x < 1:
        lo, hi = log_bounds(1 / x)
        return -hi, -lo
    a, b = x.numerator, x.denominator
    k = (a // b).bit_length() - 1
    lo, hi = reduced_log(a, b << k)
    return k*LN2[0]+lo, k*LN2[1]+hi


def double_log_cost(f, g, full):
    return f[0]+g[0]-full[1], f[1]+g[1]-full[0]


def truncate(bounds):
    """Prove k/SHOW <= cost < (k+1)/SHOW using twice its log."""
    lo, hi = bounds
    left, right = SHOW, 2*SHOW
    while 2*log_bounds(Q(right, SHOW))[0] <= hi:
        right *= 2
    while right-left > 1:
        mid = (left+right) // 2
        if 2*log_bounds(Q(mid, SHOW))[1] <= lo:
            left = mid
        else:
            right = mid
    need(2*log_bounds(Q(left, SHOW))[1] <= lo <= hi <
         2*log_bounds(Q(left+1, SHOW))[0], "decimal not separated")
    return f"{left//SHOW}.{left%SHOW:06d}"


def integer_polynomial(coefficients, grid):
    """Clear denominators for evaluation at x=t/grid, in Horner order."""
    scale = lcm(*(a.denominator for a in coefficients))
    degree = len(coefficients)-1
    return tuple(int(scale*a) * grid**(degree-i)
                 for i, a in reversed(list(enumerate(coefficients))))


def evaluate(coefficients, t):
    result = 0
    for a in coefficients:
        result = result*t+a
    return result


def example(power, search=False):
    r = 1 << power
    N = r**4
    grid = 1 << (4*power+80)
    delta_lo, delta_hi = (Q(power*a, 2*SCALE) for a in LN2)
    c_lo = (r*r-delta_hi) / (r*r+r)
    c_hi = (r*r-delta_lo) / (r*r+r)
    need(Q(1, 4) < c_lo <= c_hi < 1 and r >= 4, "invalid quadratic")

    def u(x):
        return 1 + x/r

    def v(x, c):
        return 1 - x/r + c*x*x/(r*r)

    def polynomial(kind, j, extra, c):
        # Q(x) times the derivative of g/2+j*phi+extra*log(v)/2
        # is (N/2+j)u'v + (N-j+extra)uv'/2.
        a, b = r*r*(1-c), r*c
        if kind == "marked":
            j, extra = -j, -extra
        d = [Q(3*j-extra, 2*r),
             -a + (extra*(c-Q(1, 2))-j*(c+Q(1, 2)))/(r*r),
             3*b/2 + extra*c/(r**3)]
        if kind == "ordinary":
            return integer_polynomial(d, grid)
        # The remaining log derivatives have denominator x Q(x).
        f = 2 if kind == "full" else 1
        coeff = [Q(1), f*d[0], f*d[1]-a/N, f*d[2]+b/N]
        return integer_polynomial(coeff, grid)

    def isolate(kind, j, extra):
        polys = [polynomial(kind, j, extra, c) for c in (c_lo, c_hi)]

        def sign(t):
            p, q = (evaluate(poly, t) for poly in polys)
            if p == q == 0:
                return 0
            need(p*q > 0, ("uncertain polynomial sign", power, kind, j, t))
            return 1 if p > 0 else -1

        cuts = [-grid, grid//2, grid]
        expected = [1, -1, 1]
        if kind != "ordinary":
            cuts.insert(1, 0)
            expected.insert(0, -1)
        need([sign(t) for t in cuts] == expected, "stationary root count")
        # Each open interval contains a distinct zero.  Their number equals
        # the degree bound, so no stationary points have been missed.
        for a, b in zip(cuts, cuts[1:]):
            initial = sign(a)
            while b-a > 1:
                mid = (a+b)//2
                direction = sign(mid)
                if direction == 0:
                    a = b = mid
                elif direction == initial:
                    a = mid
                else:
                    b = mid
            yield Q(a, grid), Q(b, grid)

    def value(kind, j, extra, x, y):
        # Twice the log modulus over the entire interval [x,y].
        # u increases and v decreases for both bounding values of c.
        if kind == "full":
            real, pair = N, 2*N
        elif kind == "ordinary":
            real, pair = N//2+j, N-j+extra
        else:
            real, pair = N//2-j, N+j-extra
        need(real >= 0 and pair >= 0, "infeasible integer split")
        low = 2*real*log_bounds(u(x))[0] + pair*log_bounds(v(y, c_lo))[0]
        high = 2*real*log_bounds(u(y))[1] + pair*log_bounds(v(x, c_hi))[1]
        if kind != "ordinary":
            need(x*y > 0, "marker in stationary bracket")
            low += 2*log_bounds(min(abs(x), abs(y)))[0]
            high += 2*log_bounds(max(abs(x), abs(y)))[1]
        need(low <= high, "reversed enclosure")
        return low, high

    @lru_cache(None)
    def norm(kind, j, extra=0):
        at_one = value(kind, j, extra, Q(1), Q(1))
        other = [value(kind, j, extra, Q(-1), Q(-1))]
        for x, y in isolate(kind, j, extra):
            other.append(value(kind, j, extra, x, y))
        lo, hi = max(a for a, b in other), max(b for a, b in other)
        if at_one[0] > hi:
            return at_one, True
        need(at_one[1] < lo, ("unresolved endpoint comparison", power, kind, j))
        return (lo, hi), False

    full, unique_endpoint = norm("full", 0)
    need(unique_endpoint, "the full polynomial needs its unique maximum at one")

    def cost(j):
        return double_log_cost(norm("ordinary", j)[0], norm("marked", j)[0], full)

    # At p=1/2, four times the prescribed tilt D is -2*g(1)-2*log(2).
    four_D_lo, four_D_hi = -full[1]-2*LN2[1], -full[0]-2*LN2[0]
    ul, uh = log_bounds(u(Q(1)))
    vl, vh = log_bounds(v(Q(1), c_lo))[0], log_bounds(v(Q(1), c_hi))[1]
    four_phi_lo, four_phi_hi = 4*ul-2*vh, 4*uh-2*vl
    need(four_D_lo > 0 and four_phi_lo > 0, "tilt signs")
    tilt = (2*four_D_lo + four_phi_hi) // (2*four_phi_hi)
    need((2*tilt-1)*four_phi_hi < 2*four_D_lo and
         2*four_D_hi < (2*tilt+1)*four_phi_lo, "ambiguous nearest integer")

    # A second explicit choice aims at tau=1/4, inside the flat range.
    # Four times the corresponding shift is -2*g(1)+1.
    mid_lo, mid_hi = -full[1]+SCALE, -full[0]+SCALE
    center = (2*mid_lo + four_phi_hi) // (2*four_phi_hi)
    need((2*center-1)*four_phi_hi < 2*mid_lo and
         2*mid_hi < (2*center+1)*four_phi_lo, "ambiguous central choice")

    # phi(x) is strictly increasing. The two endpoint tests are monotone
    # in opposite directions as the integer transfer j increases.
    def find_interval(extra):
        ends = []
        for kind, start in [("ordinary", False), ("marked", True)]:
            left, right = 0, r*power
            need(right <= N//2 and norm(kind, left, extra)[1] == start and
                 norm(kind, right, extra)[1] != start, "missing transition")
            while right-left > 1:
                mid = (left+right)//2
                if norm(kind, mid, extra)[1] == start:
                    left = mid
                else:
                    right = mid
            ends.append(left if start else right)
        return ends

    def best_interval(extra):
        start = 3 + 2*extra
        first, last = (find_interval(extra) if search else CASES[power][start:start+2])
        need(0 < tilt < first <= center <= last < N//2, "unexpected transfer order")
        for j in (first, center, last):
            need(norm("ordinary", j, extra)[1] and norm("marked", j, extra)[1],
                 "cost-one test failed")
        need(not norm("ordinary", first-1, extra)[1] and
             not norm("marked", last+1, extra)[1], "the interval is not maximal")
        return first, last

    return (truncate(cost(0)), tilt, truncate(cost(tilt)),
            *best_interval(0), *best_interval(1))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true",
                        help="locate each cost-one interval before checking it")
    args = parser.parse_args()
    print("log2(r)  proportional  transfer  tilted  first0  last0  first1  last1")
    for exponent, expected in CASES.items():
        result = example(exponent, args.search)
        need(result == expected, ("table mismatch", exponent, result))
        print(exponent, *result, flush=True)
