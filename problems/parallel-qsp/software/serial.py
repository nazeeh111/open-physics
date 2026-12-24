"""One-copy QSP baseline for the same trace. Use an optimal constant offset."""
from fractions import Fraction as Q
from heapq import heappop, heappush
from math import comb, lcm

from norms import halves
from verify import positive_unit, require


def serial_bound(poly, k, precision=32):
    """The residual x^(k-1) R is odd or nonnegative even with value zero at zero.

    For either parity the maximum on [0,1] determines the full interval range.
    We assume nonnegativity on [0,1] has been established by the direct proof.
    """
    require(k >= 2 and not any(poly[1::2]), "serial benchmark needs even R and k >= 2")
    p = [Q(0)]*(k-1)+list(map(Q, poly))
    n = len(p)-1
    # Exact Bernstein coefficients on [0,1].
    a = [v/comb(n, j) for j, v in enumerate(p)]
    den = lcm(*(x.denominator for x in a))
    b = [int(x*den) for x in a]
    row = [sum(comb(j, i)*b[i] for i in range(j+1)) for j in range(n+1)]
    queue = []
    best, witness = Q(0), Q(0)

    def put(x, y, values, divisor):
        nonlocal best, witness
        for t, v in ((x, values[0]), (y, values[-1])):
            if v > best*divisor:
                best, witness = Q(v, divisor), t
        heappush(queue, (-Q(max(values), divisor), x, y, values, divisor))

    put(Q(0), Q(1), row, den)
    slack = Q(1, 2**(precision+2))
    for _ in range(8192):
        if best and -queue[0][0] <= best*(1+slack):
            break
        _, x, y, v, f = heappop(queue)
        left, right, bits = halves(v)
        put(x, (x+y)/2, left, f << bits)
        put((x+y)/2, y, right, f << bits)
    high = -queue[0][0]*(1+slack)
    require(best > 0 and high <= best*(1+4*slack), "serial precision")
    # Independent power-domain positivity check and direct lower evaluation.
    gap = [high]+[-x for x in p[1:]]
    den = lcm(*(x.denominator for x in gap))
    require(positive_unit([int(x*den) for x in gap]), "serial upper proof failed")
    require(0 <= witness <= 1 and best == sum(c*witness**i for i, c in enumerate(p)),
            "serial lower proof failed")
    divisor = 2 if k % 2 else 1
    return (best/divisor, high/divisor), high/2 if divisor == 2 else Q(0), n


def serial_chebyshev(poly, k):
    """Free offset and exact Chebyshev expansion for the single-copy trace."""
    from math import isqrt
    target = [Q(0)]*(k-1)+list(map(Q, poly))
    n = len(target)-1
    coeffs = [sum(target[i]*Q(comb(i, (i-j)//2), 2**(i-int(j > 0)))
                  for i in range(j, n+1, 2)) for j in range(n+1)]
    # Check by a different recurrence in ordinary powers.
    response = [coeffs[0]]+[Q(0)]*n
    a, b = [1], [0, 1]
    for j in range(1, n+1):
        for i, v in enumerate(b):
            response[i] += coeffs[j]*v
        c = [0]+[2*x for x in b]
        for i, v in enumerate(a):
            c[i] -= v
        a, b = b, c
    require(response == target, "incorrect serial Chebyshev expansion")
    unit = 1 << 48
    scale = lo = hi = Q(0)
    for j, v in enumerate(coeffs[1:], 1):
        scale += abs(v)
        p = (1+j)*unit**2
        q = isqrt(p)
        lo += abs(v)*q/unit
        hi += abs(v)*(q+int(q*q != p))/unit
    return coeffs[0], scale, (lo*lo, hi*hi)
