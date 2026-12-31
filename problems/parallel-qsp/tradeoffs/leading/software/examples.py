#!/usr/bin/env python3
"""Continuum norm enclosures for the finite real examples.

Decimal inputs tune the examples. From the definition of those rational
inputs on, all comparisons and all displayed intervals use integers.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import isqrt, lcm, prod


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


OMEGA = Q('0.278464542761074')
A0 = Q('0.147283932748766')
A1 = Q('1.472770771447129')
RATIO = Q('0.301194211912202') / Q('0.216915471256167')
SCALE = 10**7


def center(power, ratio):
    """Round down the unique solution of ((1+x)/(1-x))^power=ratio."""
    unit = 1 << 48
    lo, hi = -unit, unit
    while hi-lo > 1:
        mid = (lo+hi)//2
        if (unit+mid)**power * ratio.denominator <= (unit-mid)**power * ratio.numerator:
            lo = mid
        else:
            hi = mid
    return Q(lo, unit)


@lru_cache(None)
def norm(rows):
    """Integer interval for the norm, omitting a common denominator per root."""
    denominator, sites = rows
    sites = tuple(sorted((x,m) for x,m in sites if m))
    require(all(-denominator < x < denominator for x,_ in sites), 'interior roots')
    cells = [(-denominator,-denominator),(denominator,denominator)]
    for (a,_),(b,_) in zip(sites,sites[1:]):
        lo,hi = a,b
        require(lo < hi, 'distinct sites')
        while hi-lo > 1:
            k = (lo+hi)//2
            # The logarithmic derivative is strictly decreasing in the gap.
            sign = sum(Q(m,k-x) for x,m in sites)
            if sign > 0:
                lo = k
            elif sign < 0:
                hi = k
            else:
                lo = hi = k
        cells.append((lo,hi))
    lower = upper = 0
    for a,b in cells:
        lower = max(lower,prod(abs(a-x)**m for x,m in sites))
        upper = max(upper,prod(max(abs(a-x),abs(b-x))**m for x,m in sites))
    require(0 < lower <= upper, 'peak')
    return lower,upper


def example(n, r):
    if r == 2:
        points = [(-1+OMEGA/n,1)]
        ratio = 2*n/OMEGA
    elif r == 3:
        points = [(-1+OMEGA/n,1),(1-2*OMEGA/n,2)]
        ratio = 2*OMEGA/n
    else:
        points = [(-1+A0/n,1),(-1+A1/n,1),(1-Q(1,5*n),1)]
        ratio = 2*n*RATIO
    power = n-sum(m for _,m in points)
    points.append((center(power,ratio),power))
    D = lcm(*(x.denominator for x,_ in points))
    require(D > 10**16, 'resolution')
    roots = tuple(int(x*D) for x,_ in points)
    counts = tuple(m for x,m in points)

    def bounds(row):
        return norm((D,tuple(zip(roots,row))))

    low,high = bounds(counts)
    rows = []
    # By exchange the first factor omits the first exceptional root.
    for take in product(*(range(m+1) for m in counts[1:-1])):
        f = (0,*take,n//2-sum(take))
        g = tuple(a-b for a,b in zip(counts,f))
        require(min(*f,*g) >= 0 and sum(f)==sum(g)==n//2,'allocation')
        a,b = bounds(f)
        c,d = bounds(g)
        left = isqrt((SCALE*a*c)**2 // (n*high**2))
        right = 1+isqrt((SCALE*b*d)**2 // (n*low**2))
        rows.append((left,right,take))
    rows.sort()
    x,y,_ = rows[0]
    require(0<y-x<=2,'displayed interval')
    require(all(y<z[0] for z in rows[1:]),('undecided best row',n,r,rows))
    return x,y,len(rows)


def write_decimal(k):
    return f'{k//SCALE}.{k%SCALE:07d}'


if __name__=='__main__':
    checked=0
    print('n and normalized cost intervals for two, three and four sites')
    for n in (32,128,512,2048):
        entries = []
        for r in (2,3,4):
            lo,hi,rows = example(n,r)
            entries.append(f'[{write_decimal(lo)}, {write_decimal(hi)})')
            checked+=rows
        print(n,*entries,flush=True)
    require(checked==32,'allocation count')
    print('Certified',checked,'allocations up to exchange.')
