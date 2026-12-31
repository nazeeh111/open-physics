"""Sharpen the signed edge estimate where Robin bounds on a regular interval are unavailable."""
from fractions import Fraction as Q
from math import isqrt
from functools import lru_cache
from collections import Counter
ONE=10**13
def root(x):
    s=isqrt((x.numerator*ONE**2)//x.denominator)
    assert (s+1)**2*x.denominator>x.numerator*ONE**2
    return Q(s,ONE)
@lru_cache(None)
def high(x,p): # upper x^(-p/25)
    assert x>0 and p>0
    # float only proposes an integer, verified by exact powers
    v=int(ONE*float(x)**(-p/25))+8
    assert v>0 and Q(v,ONE)**25*x**p>1
    return Q(v,ONE)
def universal():
    p=Q(9,25);t=1-p;d=Q(1,32)
    # q triple sensitivity and conversion from arclength
    assert 3*Q(157,1000)**2>Q(27,100)**2
    assert (Q(27,100)**2*3/(4*Q(23,100)**2))**25 * Q(97,100)**18 >1
    # weighted trace via singular excess above d^-p
    gamma=Q(451,1000)
    assert 2*Q(1893,10000)*(1+Q(1893,10000))<=gamma
    # log 32 < 7/2 using exp(7/2)>32
    import math
    assert sum(Q(7,2)**k/math.factorial(k) for k in range(16))>32
    assert Q(7,2)**25*d**9>1 and Q(11,100)**25>d**16
    I=p/t*Q(11,100)*(root(gamma)+Q(1,ONE)+root(Q(7,2)+1+1/t)+Q(1,ONE))**2
    assert Q(1,2)**9>t**16
    R=p*Q(11,100)/2
    assert Q(7,2)*gamma+I+2*(root(I*R)+Q(1,ONE))<Q(5,2)
    # Residual curvature inside old caps. Jeong's formula with the edge term omitted.
    b=Q(85,1000);a=Q(651,100000);z=Q(127,125)
    assert z*z>1+Q(175,1000)**2
    assert sum(Q(13,5)**k/math.factorial(k) for k in range(16))>b/a
    d=Q(7,20);p=Q(32,25)
    H=a**2*high(a,18)/p
    L=H*(Q(13,5)+1/p-Q(1,2)+a*a*Q(13,5)/(b*b-a*a))
    assert Q(5,4)*z**3*Q(23,100)**2*(1+1/d)*L<Q(1,1000)
    assert Q(5,4)*z*Q(23,100)**2*2*(1+d)*H/(b*b-a*a)<Q(4,125)
    # The mixed term of the affine trace can have either orientation.
    aa=Q(16,25)
    mu=1-2*aa/(1+aa)
    nu=1-4*aa/(1+aa)+4*aa/(2+aa)
    assert nu+10*mu**2<Q(9,10)
def revised(f,lo,J0,J1,vol,cr,pt,T,tags,side,seam,dist,base,det,diam2,ell,knots,reserve=Q(0)):
    d=min(map(Q,lo))
    w=Q(999,1000) if f!=2 and d<=Q(85,1000) else Q(1)
    V=Q(0)
    if f!=2 and d>0:
        V=Q(23,100)**2*high(min(Q(14,100),d),18)
        if w<1:V+=Q(4,125)
    C=diam2/(2*vol*ell)
    tk=2*cr*(1+cr)*C
    loss=Q();costs=[];prices=[]
    for k,t in enumerate(tags):
        s=side(t)
        name=seam[f][s[0]] if s else ''
        idx=s[1] if s is not None else None
        if name.startswith('-'):idx=19-idx;name=name[1:]
        if name and name!='8' and (idx==19 or idx==0 and name not in ('12','flat12')):
            assert d==0 and not any(base[k])
            # opposite edge of K, parametrized by unit interval
            d2=dist(t)/ell
            slow=root(J0*det*d2)
            fast=root(J1*d2)+Q(1,ONE)
            assert Q(1,2000)<slow<=fast<Q(1,125)
            r=Q(157,1000)*fast*high(slow,9)
            # E_error via weighted-trace lemma
            loss+=Q(5,2)*C*r
            prices.append(r)
            costs.append((Q(),Q()))
        else:
            loss+=base[k][0]*tk
            costs.append(base[k]);prices.append(Q())
    assert 0<=reserve<Q(9,10)
    w-=reserve
    ev=max(Q(1,100),5*V*pt/w)
    er=max(Q(1,22),3*loss/w)
    ak=w-(1+1/ev)*V*pt-(1+1/er)*loss
    assert ak>0
    return w,V,ev,er,ak,prices,costs
