"""Test the total nonscalar compression on exactly a specified support.

Every number in this file is an integer or a ratio of integers.
"""
import json
from itertools import product
from math import comb
from pathlib import Path
from pair import upper
from three import check

# Split into the first 7-k sites and the k sites of interest.
# Entries are (kind, first weight, second weight, multiplier).
identities={
    5:(48,74,[
        ('A',0,2,45),('A',0,3,102),('A',1,0,422),('A',1,2,117),
        ('A',2,0,350),('A',2,1,36),('A',2,2,63),('S',0,0,148),
        ('S',0,1,72),('S',1,0,124),('S',2,0,76),('D',0,0,-484),
        ('D',0,1,-192),('D',0,2,-72),('D',1,0,-136),('D',1,1,-36),
        ('D',2,0,-100)]),
    6:(3,40,[
        ('A',0,1,8),('A',0,2,8),('A',0,3,12),('A',1,0,88),
        ('A',1,2,24),('S',0,1,20),('S',1,0,24),('D',0,0,-62),
        ('D',0,1,-22),('D',0,2,-13),('D',1,0,-20),('D',1,1,-6)]),
    7:(15,688,[
        ('A',0,2,112),('A',0,3,96),('S',0,0,368),('S',0,1,168),
        ('D',0,0,-455),('D',0,1,-123),('D',0,2,-89)])
}


def coeff(n,i,j):
    return sum((-1)**t * comb(j,t) * 3**(i-t)*comb(n-j,i-t) for t in range(i+1))


def transform(n,kind,i,j,u,v):
    x=128*int((i,j)==(u,v))
    y=3*coeff(n,i,u)*coeff(7-n,j,v)
    return {'A':x,'D':y-x,'S':(-1)**(u+v)*y}[kind]


def columns(n):
    return product(range(n+1),range(8-n))


def identity(k,record):
    n=7-k
    den,constant,terms=record
    check(den>0 and constant>0,'nonpositive lower bound')
    for tag,i,j,c in terms:
        check((i,j) in columns(n),'index range')
        check(c>0 or (tag=='D' and i+j<=2),'inadmissible sign')
    for u,v in columns(n):
        lhs=den*transform(n,'D',0,k,u,v)
        rhs=constant*transform(n,'A',0,0,u,v)
        rhs+=sum(c*transform(n,tag,i,j,u,v) for tag,i,j,c in terms)
        check(lhs==rhs,'split identity')
    print('Weight',k,'defect at least',constant,'/',den)


def goal(k):
    if k==3:
        return {(1,0):2,(2,0):2,(3,0):2,(0,1):-3,(0,2):-3,(0,3):-3,(0,4):-3}
    return {(0,4):2,(0,1):-1,(0,2):-2,(1,1):3,(2,1):3,(3,1):3}


def small(k,path):
    c,i,j=(1,3,0) if k==3 else (6,0,4)
    for u,v in columns(3):
        lhs=c*transform(3,'A',0,0,u,v)-2*transform(3,'D',i,j,u,v)
        rhs=128*goal(k).get((u,v),0)
        # Use the low-support zero defects to pass from the split
        # transform to the marginal identity in the paper.
        if k==3:
            lhs-=2*sum(transform(3,'D',a,0,u,v) for a in range(3))
        else:
            lhs+=sum(2*(3-b)*transform(3,'D',0,b,u,v) for b in range(3))
        check(lhs==rhs,'low-weight support identity')
    if path:
        data=json.loads(Path(__file__).with_name(path).read_text())
        num,den=upper(3,goal(k),data,pure=(k==4))
        gap=c*den-num
        check(num*1000 < (630 if k==3 else 5975)*den,'insufficient support bound')
        print('Weight',k,'defect at least',gap,'/',2*den,'pure' if k==4 else 'all')


if __name__=='__main__':
    for k in (5,6,7):identity(k,identities[k])
    data=json.loads(Path(__file__).with_name('threebody.json').read_text())
    num,den=upper(3,{(1,0):1,(2,0):1,(3,0):1},data)
    check(num*2000<943*den,'three-site mass bound missed')
    print('Unrestricted triple mass below 0.4715.')
    small(3,'defect3.json')
    small(4,'defect4.json')
    # Verify the two Cauchy--Schwarz estimates after clearing denominators.
    from fractions import Fraction as F
    z=[F(1)]*5+[F(1,3),F(0),F(0)]
    check(sum(z)==F(16,3),'acceptance budget')
    check(sum((a-F(2,3))**2 for a in z)==F(14,9),'centered norm')
    check(sum(((a-b)/2)**2 for a,b in zip(z,z[::-1]))==F(11,9),'odd norm')
    check(F(14,72)*F(943,2000)<(F(969455,10**6)-F(2,3))**2,'recovery bound')
    check(F(11,72)*F(221120,10**6)<(F(850467,10**6)-F(2,3))**2,'pure bound')
    print('Both recovery bounds verified.')
