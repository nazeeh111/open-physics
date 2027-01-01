"""Exploratory critical points only. The final verifier uses integers."""
from decimal import Decimal as D,getcontext
from fractions import Fraction as Q
import json,sys
from pathlib import Path
from math import prod
getcontext().prec=80
def cv(t):
    q=Q(t)
    return D(q.numerator)/D(q.denominator)
rows=json.loads(Path('band.json').read_text())['sites']
sites=[(cv(row[0]),cv(0 if len(row)==2 else row[1])**2) for row in rows]
all8=tuple(range(8))
def terms(sel,x,w):
    ds=[(x-sites[i][0])**2+sites[i][1]+w for i in sel]
    v=prod(ds)
    h=[2*(x-sites[i][0]) for i in sel]
    dx=sum(e/t for e,t in zip(h,ds))
    dy=sum(1/t for t in ds)
    dxx=sum((2*t-e*e)/t**2 for e,t in zip(h,ds))
    dxy=-sum(e/t**2 for e,t in zip(h,ds))
    dyy=-sum(1/t**2 for t in ds)
    return v,dx,dy,dxx,dxy,dyy
x=D('-.897')
for _ in range(12):
    p,px,py,pxx,*_=terms(all8,x,0)
    x-=px/pxx
print('peak',x,'p',p,'M',p.sqrt())
p0=p
def run(sel,aa,bb,endpoint=False):
    other=tuple(i for i in all8 if i not in sel)
    x,w=D(aa),D(bb)
    for _ in range(10):
        if endpoint:
            x=D(aa)
        A,a,b,ax,ay,by=terms(sel,x,w)
        B,c,d,cx,cy,dy=terms(other,x,w)
        e=A*B-p0
        ex=A*B*(a+c)
        ew=A*B*(b+d)
        f=a*d-c*b
        fx=ax*d+a*cy-cx*b-c*ay
        fw=ay*d+a*dy-cy*b-c*by
        det=ex*fw-ew*fx
        if endpoint:
            w-=e/ew
        else:
            w-=(ex*f-fx*e)/det
            x-=(fw*e-ew*f)/det
    print('x',x,'w',w,'v',w.sqrt(),'A',A,'dA/dw−dB/dw',b-d)
    return A
for sel,xx,ww in [((0,3,4,7),'-.649','.0204'),((0,2,5,7),'.013','.0394')]:
    A=run(sel,xx,ww)
    B=run(tuple(i for i in all8 if i not in sel),'-1','.0016',True)
    print('robust slot',sel,'cost squared',A*B/p0, 'cost',(A*B/p0).sqrt())
