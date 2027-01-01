"""Bound every pair on a zero-field antiferromagnetic spin ladder.

Reconstruct 91 secants with 64 distinct periodic endpoints. See docs/pairs.md for
the reflection, open-section and interpolation arguments. Floating
eigensolvers only propose bases. The acceptance tests use integers.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm, ceil

import numpy as np

from quantum_ruler.geometry import up
from quantum_ruler.matching import _ln_interval
from tools.pressure import integer_spectrum, blocks, exp_upper


@lru_cache(None)
def periodic():
    """Signed orbit basis is fixed by geometry. Separate the two couplings."""
    bands=[]
    for m in range(7):
        for (w,a),(v,b) in zip(blocks(6,Q(1),m),blocks(6,Q(1,2),m),strict=True):
            if not np.array_equal(w,v):
                raise ArithmeticError("incompatible orbit bases")
            bands.append((w,b-a,2*a-b,1 if m==6 else 2))
    return bands


@lru_cache(None)
def opened(n):
    """Open n-rung sections in an unprojected magnetization basis."""
    out=[]
    edges=[(i,i+2,0) for i in range(2*n-2)]+[(i,i+1,1) for i in range(0,2*n,2)]
    for m in range(n+1):
        index={x:i for i,x in enumerate(j for j in range(1<<(2*n)) if j.bit_count()==m)}
        size=len(index)
        a=np.zeros((2,size,size),dtype=np.int64)
        for x,i in index.items():
            for site,end,t in edges:
                if (x>>site ^ x>>end)&1:
                    a[t,i,i]-=1
                    a[t,i,index[x^(1<<site)^(1<<end)]]+=2
                else:
                    a[t,i,i]+=1
        out.append((np.ones(size,dtype=np.int64),a[0],a[1],1 if m==n else 2))
    return out


def _log(z,i):
    """Bound ln(z) above (i=1) or below (i=0), for z >= 1."""
    if z<1:
        raise ArithmeticError("shift failed")
    k=z.numerator.bit_length()-z.denominator.bit_length()
    if z < 1<<k:
        k-=1
    value=k*_ln_interval(Q(2))[i]+_ln_interval(z/(1<<k))[i]
    return Q((ceil if i else int)(value*10**10),10**10)


def log_z(n,x,y):
    """Lower log Z for open four, upper for open two or periodic six.

    Underestimating each eigenvalue of -H gives a lower exponential
    sum for the open four. For the other two use H and the upper sum.
    """
    if n not in (2,4,6) or type(x) is not Q or type(y) is not Q or min(x,y)<0:
        raise ValueError("need an allowed size and nonnegative rational couplings")
    d=lcm(x.denominator,y.denominator)
    j,r=int(x*d),int(y*d)
    if max(j,r)>400:
        raise ValueError("outside the integer input guard")
    scale=10**7
    hist=Counter()
    bands=periodic() if n==6 else opened(n)
    for w,a,b,k in bands:
        block=j*a+r*b
        eig=integer_spectrum(w,(-block if n==4 else block))
        for t in eig:
            hist[t*scale//(4*d)]+=k
    if sum(hist.values())!=1<<(2*n):
        raise ArithmeticError("incomplete spectrum")
    e0=min(hist)
    if n!=4:
        z=sum(m*exp_upper(Q(e-e0,scale)) for e,m in hist.items())
        return _log(z,1)-Q(e0,scale)
    # 1 / upper(exp(-t)) <= exp(t). Floor on a common grid before adding.
    z=Q(sum(m*((1<<48)//exp_upper(Q(e-e0,scale))) for e,m in hist.items()),1<<48)
    return _log(z,0)+Q(e0,scale)


def grid(kind):
    if kind=='hot':
        return Q(1),Q('.25'),Q('.025'),26,Q(1),1
    if kind=='leg':
        return Q('1.145'),Q('.105'),Q('.025'),26,Q(1),1
    if kind=='rung':
        return Q('.815'),Q('.085'),Q('.040'),36,Q(9,4),2
    raise ValueError("expected leg or rung")


def vertex(kind,index):
    edge,d,h,count,_,factor=grid(kind)
    if type(index) is not int or not 0<=index<=count:
        raise ValueError("invalid grid position")
    x,y=(edge,index*h) if kind!='rung' else (index*h,edge)
    a,b=(x+d,y) if kind!='rung' else (x,y+d)
    lo=(log_z(4,x,y)-log_z(2,x,y))/4
    hi=log_z(6,a,b)/12
    return (hi-lo)*factor/d


def verify():
    for kind,goal in [('hot',Q('.246')),('leg',Q('.248')),('rung',Q('.227'))]:
        _,d,h,count,curvature,factor=grid(kind)
        top=max((vertex(kind,i),i) for i in range(count+1))
        cost=factor*curvature*h*h/(8*d)
        best=top[0]+cost
        print(kind,'vertices',count+1,'maximum at',top[1],up(top[0],10),
              'curvature cost',up(cost,10),'bound',up(best,10),flush=True)
        if best>=goal:
            raise ArithmeticError("required secant bound not certified")
    print("PASS 91 pressure comparisons and three interpolation bounds",flush=True)


if __name__=="__main__":
    verify()
