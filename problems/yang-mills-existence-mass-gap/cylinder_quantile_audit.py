"""Finite controls for cosine windows and weighted two-point mixtures."""
from fractions import Fraction as F
from itertools import product
from math import cos, sqrt, pi

def conv(c,r):
    x=0.; y=[]
    for a in c:
        x=a+r*x
        y.append(x)
    x=0.
    for i in range(len(c)-1,-1,-1):
        y[i]+=r*x
        x=c[i]+r*x
    return y

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
count=0
for r,t,n in product((.1,.45,.8), (0.,.37,1.2,pi), (64,128,256,512)):
    c=[cos((j+1)*t) for j in range(n)]
    c=[x/sqrt(dot(c,c)) for x in c]
    a=c+[0.]*n
    b=[0.]*n+c
    y=conv(a,r)
    S=(1-r*r)/(1+r*r-2*r*cos(t))
    assert abs(dot(a,y)-S)<80/n
    assert abs(dot(y,b))<80/n
    assert sum((x-S*z)**2 for x,z in zip(y,a))<500/n
    assert abs(S*(1+r)/(1-r)-1-4*r*cos(t/2)**2/(1+r*r-2*r*cos(t)))<1.e-11
    count+=1
print("two-window Toeplitz checks",count)
mix=0
for a,b in product(range(1,30),repeat=2):
    p=F(b,a+b); q=1-p; m=p*a+q*b
    assert p*a==q*b
    assert 1-p*p-q*q==m/(a+b)
    assert m*(F(1,a)+F(1,b))==2
    mix+=1
print("centered two-point identities",mix)
cross=0
for a,b,c,d in product(range(1,9),repeat=4):
    if a>=b or c>=d:continue
    assert F(1,a+c)+F(1,b+d)>F(1,a+d)+F(1,b+c)
    cross+=1
print("opposite-order swaps",cross)
