#!/usr/bin/env python3
"""A simultaneous adjustment of two growing endpoint counts.

All locations are the specified rational numbers. The 40 trial allocations
illustrate the count changes. Pairwise tests bound all other allocations.
"""
from functools import lru_cache
from math import prod

N = 1 << 20
M = 1 << 14
UNIT = 10**10
REFINE = 1 << 20
D = N*UNIT*REFINE
ROOTS = tuple(x * REFINE for x in (
    -(N+1)*UNIT, -N*UNIT+46268845690500, -25981280393,
    N*UNIT-46271889908315, (N+1)*UNIT))
FULL = (1,M,N-2*M-3,M+1,1)
PREC = 1 << 72
SHOW = 10**7


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def series(a, b):
    """Return a lower bound for PREC log((b+a)/(b-a)), a/b in [0,1/3]."""
    require(0 <= 3*a <= b and b>0, 'series domain')
    # 25 directed floors lose <25, and the remaining series loses <1.
    require(2*PREC*9 < 8*51*3**51, 'tail')
    return sum((2*PREC*a**j)//(j*b**j) for j in range(1,50,2))


LN2 = series(1,3)


@lru_cache(None)
def logs(k):
    require(k>0, 'log domain')
    b = k.bit_length()-1
    lo = b*LN2 + series(k-(1<<b),k+(1<<b))
    return lo, lo+(b+1)*26


@lru_cache(None)
def cells(counts):
    rows=tuple((x,m) for x,m in zip(ROOTS,counts) if m)
    def positive(t):
        # The sign of sum m/(t-x), clearing denominators.
        p = prod(t-x for x,m in rows)
        return sum(m*(p//(t-x)) for x,m in rows)*p > 0
    points=[-D]+[x for x,m in rows if -D<x<D]+[D]
    intervals=[(-D,-D),(D,D)]
    for a,b in zip(points,points[1:]):
        lo,hi=a,b
        # On each open interval the log derivative is strictly decreasing.
        # If there is no zero this retains the appropriate endpoint.
        while hi-lo > 1:
            mid=(lo+hi)//2
            if positive(mid):
                lo=mid
            else:
                hi=mid
        intervals.append((lo,hi))
    return tuple(intervals)


@lru_cache(None)
def norm(counts):
    rows=tuple((x,m) for x,m in zip(ROOTS,counts) if m)
    values=[]
    for a,b in cells(counts):
        # Evaluate at a non-root and bound all distances on this cell.
        p = b if any(a==x for x,m in rows) else a
        require(all(p!=x for x,m in rows),'test point')
        low=sum(m*logs(abs(p-x))[0] for x,m in rows)
        high=sum(m*logs(max(abs(a-x),abs(b-x)))[1] for x,m in rows)
        values.append((low,high))
    return max(a for a,b in values),max(b for a,b in values)


def rows_for(d, r, left, right):
    a,b=(1+left)//2,(M+d-left)//2
    e,f=(M+1+r-right)//2,(1+right)//2
    row=(a,b,N//2-a-b-e-f,e,f)
    other=tuple(v-u for u,v in zip(row,FULL))
    require(min(row+other)>=0 and sum(row)==sum(other)==N//2,'balanced')
    require(2*(a+b)-M-1==d and 2*(e+f)-M-2==r,'end totals')
    return row,other


def cost(d, r, left, right):
    row,other=rows_for(d,r,left,right)
    f0,f1=norm(row)
    g0,g1=norm(other)
    p0,p1=norm(FULL)
    low=f0+g0-p1+logs(SHOW)[0]-logs(1024)[1]
    high=f1+g1-p0+logs(SHOW)[1]-logs(1024)[0]
    l,r=0,1
    while logs(r)[0]<=high:
        r*=2
    while r-l>1:
        t=(r+l)//2
        if logs(t)[1]<=low:
            l=t
        else:
            r=t
    require(l>0 and logs(l)[1]<=low<=high<logs(l+1)[0], (d,l,'precision'))
    return l


def display(k):
    return f'{k//SHOW}.{k%SHOW:07d}'


if __name__=='__main__':
    require(sum(FULL)==N and tuple(sorted(ROOTS))==ROOTS,'input')
    print('d left-sign right-sign minimum within this row family, divided by sqrt(n)')
    minima=[]
    for d in range(-9,10,2):
        tested=sorted((cost(d,d-1,x,y),x,y) for x in (-1,1) for y in (-1,1))
        value,left,right=tested[0]
        require(value<tested[1][0],'winner')
        minima.append((value,d))
        print(d,left,right,f'[{display(value)}, {display(value+1)})')
    minima.sort()
    require(minima[0][1]==7 and minima[0][0]<minima[1][0],'lowest tested cost')
    print('All 40 allocations enclosed.')


def restrict(first, second):
    """Any optimizer must survive all inequalities from the four probes."""
    winner=rows_for(*first)
    ceiling=2*sum(norm(row)[1] for row in winner)
    # The endpoints and one sample in each of the two large interior gaps.
    test=[-D,D]+[a for a,b in cells(FULL)[3:5]]
    require(len(set(test))==4 and not set(test).intersection(ROOTS),'four probes')
    lower=[tuple(logs(abs(t-z))[0] for z in ROOTS) for t in test]
    kept=[]
    # Exchanging the factors fixes the sign of the left outer singleton.
    for right in (-1,1):
        cuts=[]
        for p in lower:
            for q in lower:
                delta=[u-v for u,v in zip(p,q)]
                base=sum(m*(u+v) for m,u,v in zip(FULL,p,q))
                base+=delta[0]-delta[1]+right*(delta[4]-delta[3])
                cuts.append((delta[1]-delta[2],delta[3]-delta[2],ceiling-base))
        for d in range(1-M,2+M,2):
            lo=right-(M+1)
            hi=right+(M+1)
            for a,b,c in cuts:
                rhs=c-a*d
                if b>0:
                    hi=min(hi,rhs//b)
                elif b<0:
                    lo=max(lo,-((-rhs)//b))
                elif rhs<0:
                    hi=lo-1
                if hi<lo:
                    break
            for r in range(lo+(lo%2),hi+1,2):
                kept.append((d,r,1,right))
    require(first in kept,'incumbent survived')
    print('Probe survivors',len(kept),'of',2*(M+1)*(M+2),flush=True)
    require(len(kept)<200,('too many cases for direct check',len(kept)))
    scored=sorted((cost(*row),row) for row in kept)
    print('Surviving allocations',scored)
    require(scored[0][1]==first and scored[0][0]==second,'incumbent')
    require(all(x>second for x,row in scored[1:]),'unique')
    print('Unique optimum up to exchange',first)


if __name__=='__main__':
    restrict((-7,-6,1,1),minima[0][0])
