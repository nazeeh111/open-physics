"""Algebraic controls on the Gaussian kernel and near-chart localization."""
from fractions import Fraction as F
from itertools import product
from math import asin, prod, sqrt


osc=0
for n,d in product(range(1,21),range(1,17)):
    r=1+F(n,d)
    c=(r+1/r)/2
    h=(r-1/r)/2
    spectral=2*(c-1)
    assert h*h==spectral+spectral*spectral/4
    assert h*h>=spectral
    assert c-1/(c+h)==h
    assert c+h==r
    assert not c-1/(c+spectral/2)==spectral/2
    osc+=1

def partition(p):
    return ((1-p*p)/(1+p*p),2*p/(1+p*p))

sequences=0
for size in range(1,5):
    for r in product(range(4),repeat=size):
        seq=[partition(F(v,4)) for v in r]
        assert sum(prod(seq[j][k]**2 for j,k in enumerate(index))
                   for index in product(range(2),repeat=size))==1
        sequences+=1

near=0
for k,l in product(range(31),repeat=2):
    x,y=F(k,30),F(l,30)
    u,v=partition(x),partition(y)
    dist2=sum((a-b)**2 for a,b in zip(u,v))
    overlap=sum(a*b for a,b in zip(u,v))
    assert 2*overlap==2-dist2
    assert dist2<=4*(x-y)**2
    if abs(x-y)<=F(1,8):
        assert overlap>=1-2*(x-y)**2
        near+=1

# Numeric grid of U(1) chords and radial chart derivatives.
chords=0
from math import cos, sin
for j,k in product(range(-24,25),repeat=2):
    x,y=j/8,k/8
    sx=x/sqrt(1+16*x*x)
    sy=y/sqrt(1+16*y*y)
    chord=2*abs(sin((sx-sy)/2))
    assert chord<=abs(sx-sy)+1e-14<=abs(x-y)+2e-14
    assert abs(1-cos(sx-sy)-chord**2/2)<1e-14
    chords+=1
print(osc,"Gaussian identities,",sequences,"product partitions,",near,
      "near-pair inequalities,",chords,"numeric chord checks")
