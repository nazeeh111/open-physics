"""Exact controls for one arbitrary root and an otherwise free half interval."""
from fractions import Fraction as Q
from math import prod
from random import Random


def require(ok):
    if not ok:
        raise ArithmeticError("half-interval comparison failed")


require((Q(8,9)*(1+Q(68,25))*2)**5 < 24**3)
require((3*(1+Q(68,25)))**5 < 24**4)
A=Q(728,27)
require(((A-1)**2/(4*A))**3<16**2)
count=0
for n in range(4,124,2):
    m=n-2
    c=Q(2*n-1,(n-1)**2)
    for k in range(101):
        a=Q(k,100)
        if a==1:
            gs=m
        else:
            gs=(1-a**m)/(1-a)
        require(gs/(1+a**m)<=Q(m,2)+Q(1,4)<1/c)
        count+=1
print('q=2 power comparison cases',count)

# Use common mesh 1/P for both the exact input roots and test interval edges.
# Every distance is measured in mesh units. Each squared-norm bound is thus
# multiplied by P^(2*degree); factors cancel in the ratio.
P=1024
rng=Random(230)
cases=0
for d,q in ((2,2),(3,2),(4,2),(2,3),(2,4),(2,8),(4,5),(4,8),(7,3)):
    n=d*q
    m=n-1
    # Exact upper bracket on the one-root trial parameter u.
    left,right=Q(0),Q(1)
    for _ in range(48):
        t=(left+right)/2
        if t*n**n< (1-t)**n*m**m:
            left=t
        else:
            right=t
    # Exact lower bracket on B_1.
    p0,p1=Q(1),Q(5)
    for _ in range(35):
        c=(p0+p1)/2
        if (1+c**m)*c*right<=1+c:
            p0=c
        else:
            p1=c
    target=p0**(2*(n-q))
    for rep in range(16):
        if rep<3:
            points=[P]*(m-rep)+[P//2]*rep
            a,h=0,0
        elif rep<6:
            points=[P//2]*m
            a,h=(rep-3)*P//16,(rep-3)*P//32
        else:
            points=rng.sample(range(P//2,P+1),m)
            a,h=rng.randint(-P,2*P),rng.randint(-P,P)
        rows=sorted(points,reverse=True)
        head=rows[:q-1]
        rest=prod(rows[q-1:])
        full=0
        piece=0
        for i in range(P+1):
            v=(i-a)**2+h*h
            full=max(full,v*prod(abs(i-u) for u in rows)**2)
            if i==P:
                continue
            v=max(v,(i+1-a)**2+h*h)
            piece=max(piece,v*prod(max(abs(i-u),abs(i+1-u)) for u in head)**2)
        require(piece*rest**2*target.denominator<full*target.numerator)
        cases+=1
print('Exact half-interval assignments',cases,'mesh',P,'real and complex exceptions')
