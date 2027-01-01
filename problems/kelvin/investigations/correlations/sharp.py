"""Exact small-stencil and rational exponent checks for sharp.md."""
from fractions import Fraction as F
from itertools import combinations
from verify import H, surplus

if not __debug__:
    raise RuntimeError('Verification requires assertions. Disable Python optimization.')
Y = ((0, 0), (3, 0), (0, 3))
G = (1, 1)
X = tuple((3-2*a, 3-2*b) for a, b in Y)
points = Y+X+(G,)


def collinear(i, j, k):
    a, b = points[i]
    c, d = points[j]
    e, f = points[k]
    return (a-e)*(d-f) == (b-f)*(c-e)


def stencil():
    lines = {tuple(sorted((i, 3+(i+1) % 3, 3+(i+2) % 3))) for i in range(3)}
    lines |= {(i, 3+i, 6) for i in range(3)}
    assert {p for p in combinations(range(7), 3) if collinear(*p)} == lines
    for row, (x, g) in enumerate((((2, 2, 1), 2), ((2, 0, 1), 1))):
        terms = [surplus(x[(i+1) % 3], i, x[(i+2) % 3]) for i in range(3)]
        terms += [surplus(x[i], g, i) for i in range(3)]
        assert sum(terms) == 1 and terms[3*row] == 1
    print("nondegenerate seven-point stencil, six collinear triples, two witness orbits")


def power_interval(x, beta):
    # Isolate x^beta to within 10^-22 by integer powers.
    x = F(x)
    p, q = beta.numerator, beta.denominator
    unit = 10**22
    left, right = 0, 5*unit
    lhs = x.denominator**p
    rhs = x.numerator**p*unit**q
    while right-left > 1:
        middle = (left+right)//2
        if middle**q * lhs <= rhs:
            left = middle
        else:
            right = middle
    assert left**q*lhs <= rhs < right**q*lhs
    return F(left, unit), F(right, unit)


def moment(beta):
    # Directly expand the signed density on its five positive-length intervals.
    knots = (F(0), F(2, 3), F(4, 3), F(2), F(8, 3), F(4))
    lo, hi = F(0), F(0)
    for a, b in zip(knots, knots[1:]):
        r = (a+b)/2
        coeffs = [F(0) for _ in range(5)]
        if r < 2:
            coeffs[1] += F(1, 2)
        for scale, factor in ((1, 2), (2, -1)):
            if r/scale < 2:
                for j, c in enumerate((0, F(1, 2), 3, F(-3, 2))):
                    coeffs[j] += F(factor*c, scale**(j+1))
        for scale, factor in ((1, 1), (2, 1), (3, -1)):
            w = 3*r/scale
            if w < 4:
                for j, c in enumerate(H[int(w > 2)]):
                    coeffs[j+1] += F(factor*c*3**j, 2*scale**(j+2))
        for x, sign in ((a, -1), (b, 1)):
            rational = sign*sum(c*x**(j+2)/(j+2+beta) for j, c in enumerate(coeffs))
            bracket = [rational*t for t in power_interval(x, beta)]
            lo += min(bracket)
            hi += max(bracket)
    assert hi-lo < F(1, 10**15)
    return lo, hi


if __name__ == "__main__":
    stencil()
    for beta in (F(1, 8), F(17, 122), F(6, 43)):
        lo, hi = moment(beta)
        if beta == F(6, 43):
            assert hi < -F(3, 10000)
        else:
            assert lo > F(1, 1000)
        print("beta", beta, "moment times 10^9 in", (lo*10**9//1, -((-hi*10**9)//1)))
