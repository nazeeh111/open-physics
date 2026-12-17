"""Exact interval replay of the fixed-bias trace bounds, with no external packages."""
import json
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, isqrt
from pathlib import Path

from forms import (D, I, TYPES, angle, dot, form, mul, nullspace,
                   product, require)
from littles import STOP, UNIT, positive

S = 10**40
GRID = 10**8
GRAM = 10**14


class Box:
    """Interval [l/S,h/S] stored as integers."""
    __slots__=('l','h')

    def __init__(self,l,h=None):
        self.l=l
        self.h=l if h is None else h
        require(isinstance(self.l,int) and isinstance(self.h,int) and self.l<=self.h,'interval')

    def __add__(a,b):
        b=box(b)
        return Box(a.l+b.l,a.h+b.h)

    __radd__=__add__

    def __neg__(a):
        return Box(-a.h,-a.l)

    def __sub__(a,b):
        return a+(-b)

    def __rsub__(a,b):
        return b+(-a)

    def __mul__(a,b):
        if isinstance(b,int):
            return Box(a.l*b,a.h*b) if b>=0 else Box(a.h*b,a.l*b)
        b=box(b)
        t=(a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h)
        return Box(min(t)//S,-((-max(t))//S))

    __rmul__=__mul__

    def __truediv__(a,b):
        if isinstance(b,int) and b>0:
            return Box(a.l//b,-((-a.h)//b))
        b=box(b)
        require(b.l>0,'positive denominator')
        return a*Box(S*S//b.h,-((-S*S)//b.l))

    def __rtruediv__(a,b):
        return box(b)/a


def box(q):
    if isinstance(q,Box):
        return q
    if isinstance(q,int):
        return Box(S*q)
    require(isinstance(q,Q),'rational endpoint')
    return Box(q.numerator*S//q.denominator,-((-q.numerator*S)//q.denominator))


def root(x):
    x=box(x)
    require(x.l>=0,'square root')
    return Box(isqrt(x.l*S),isqrt(x.h*S)+1)


def reduced_log(p,q):
    # 1 <= p/q <= 2, v = (p-q)/(p+q)
    v=box(Q(p-q,p+q))
    v2=v*v
    s=box(0)
    for i in range(47,-1,-1):
        s=box(Q(2,2*i+1))+s*v2
    y=v*s
    return Box(y.l,y.h+1)


LOG2=reduced_log(2,1)


@lru_cache(None)
def logpoint(p):
    require(p>0,'logarithm')
    q=S
    k=0
    while p>2*q:
        k+=1
        q*=2
    while p<q:
        k-=1
        p*=2
    return k*LOG2+reduced_log(p,q)


def log(x):
    x=box(x)
    return Box(logpoint(x.l).l,logpoint(x.h).h)


def atanh(x):
    return (log(1+x)-log(1-x))/2


def expo(x):
    # |x/8| <= 3. Bound the degree-65 exponential tail by 2*3^66/66!.
    require(max(-x.l,x.h)<=24*S,'exponential domain')
    x=x/8
    y=box(1)
    for k in range(65,0,-1):
        y=1+x*y/k
    y=y+Box(-1,1)
    for _ in range(3):
        y=y*y
    return y


def kernel(z):
    # Evaluate 1/sinhc(z), including z=0.
    require(max(-z.l,z.h)<=4*S,'kernel domain')
    x=z*z
    y=box(1)
    for k in range(33,0,-1):
        y=1+x*y/(2*k*(2*k+1))
    return 1/(y+Box(0,1))


def spectral(b):
    h=atanh(root(2)*b)/root(2)
    E=[]
    for j in (1,0):
        z=h-atanh(b)+atanh(2*b)*j
        m=(log(1-2*b*b)+log(1-4*b*b)*j-log(1-b*b))/2
        r=root(h*h+z*z)
        t=(h,z,z,-h)
        E.append([((m+i*r)/4,tuple((v+i*w/r)/2 for v,w in zip(I,t))) for i in D])
    return E


def amplitudes(b):
    E=spectral(b)
    ret=[]
    for i,j in TYPES:
        if i==j:
            terms=[(expo(2*a),box(0),e) for a,e in E[i]]
        else:
            terms=[(expo(a+c),a-c,mul(e,f)) for a,e in E[i] for c,f in E[j]]
        ret.append(terms)
    return ret


def matrix(b):
    A=amplitudes(b)
    x=root(1-b*b)
    L=((1,1),((1-b)/x,(-1-b)/x))
    vals={}
    for i,j in product(range(4),repeat=2):
        if i>j:
            continue
        g=[box(0)]*4
        for e,a,c in A[i]:
            for f,h,d in A[j]:
                w=e*f*kernel(a-h)/2
                g=[p+w*q*r for p,q,r in zip(g,c,d)]
        for u,v in TYPES:
            y=sum(k*L[u][h//2]*L[v][h%2] for h,k in enumerate(g))
            vals[i,j,u,v]=vals[j,i,u,v]=y
    return form(vals,box(1))


def div(a,b):
    # Binary KL for means a and b. Never take the logarithm of zero.
    res=box(0)
    for i in D:
        p=1+i*a
        if p.h==0:
            continue
        res=res+p*(log(p)-log(1+i*b))/2
    return res


def score(s,b,lam,delta):
    a=box(s)
    return (3*delta/2-lam*(a-b)/(2*root(1-b*b))
            -div(a*root(2),b*root(2))-div(2*a,2*b)/2
            +2*div(a,b)-box(s**4/100))


def checkrow(row):
    u,v,margin,*c=row
    require(len(c)==len(nullspace())+1 and all(type(t) is int for t in row),'data')
    a=Q(u,GRID)
    b=box(a)
    r=Q(v,GRID)
    require(STOP<=a<r<=Q(1,2),'interval')
    lam=box(Q(c.pop(),GRAM))
    f,g=angle()
    t=b/root(1-b*b)
    d=box(Q(margin,GRAM))
    require(d.l>0,'margin')
    M=matrix(b)
    H=[m+box(Q(dot(c,h),GRAM))+lam*(box(p)-t*q)
       for m,h,p,q in zip(M,zip(*nullspace()),f,g)]
    require(max(y.h-y.l for y in H)*UNIT<=S,'matrix rounding')
    positive([Q(y.l,S) for y in H],36-((-d.h*UNIT)//S))
    for s in (a,r):
        require(score(s,b,lam,d).l>0,('endpoint',u,v,s))
    return a,r


def verify():
    require(18*S<8*97*3**97,'log tail')
    require(2*3**66*S<factorial(66),'exponential tail')
    require(2*4**68*S<factorial(69),'kernel tail')
    rows=json.loads(Path(__file__).with_name('knots.json').read_text())
    stop=STOP
    for row in rows:
        l,r=checkrow(row)
        require(l==stop,'no gap')
        stop=r
    require(stop==Q(1,2),'right endpoint')
    print(len(rows),'Gram matrices verified, covering',STOP,'through',stop)


if __name__=='__main__':
    verify()
