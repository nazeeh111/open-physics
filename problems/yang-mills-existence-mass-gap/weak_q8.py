#!/usr/bin/env python3
"""Projection, grouping and entropy comparison on a noncommuting finite square.

A finite Q8 test isolates normalization. No large-volume estimates involved.
Kernels and traces are integer matrices up to explicit common factors.
"""
from math import log
from fractions import Fraction
from itertools import product

G=(1,2,3,4,-1,-2,-3,-4)

def mul(a,b):
    p,q=abs(a),abs(b)
    x=q if p==1 else p if q==1 else -1 if p==q else (
        9-p-q if (q-p)%3==1 else p+q-9)
    return x if a*b>0 else -x

def inv(a):
    return a if abs(a)==1 else -a

def defect(a):
    return 0 if a==1 else 2 if a==-1 else 1

def mm(A,B):
    return [[sum(u*v for u,v in zip(row,col)) for col in zip(*B)] for row in A]

def tr_word(*args):
    a=args[0]
    for b in args[1:]:
        a=mm(a,b)
    return sum(row[i] for i,row in enumerate(a))

def power(a,m):
    if m==0:
        return [[int(x==y) for x in G] for y in G]
    if m==1:
        return a
    h=power(a,m//2)
    tmp=mm(h,h)
    return tmp if m%2==0 else mm(tmp,a)

def check(v,msg):
    if not v:
        raise ArithmeticError(msg)

def test():
    proj=[[sum(mul(mul(g,x),inv(g))==y for g in G) for y in G] for x in G]
    ident8=[[8*int(x==y) for x in G] for y in G]
    check(mm(proj,proj)==mm(ident8,proj),"projector")
    face=[[int(x==y)*2**(2-defect(x)) for y in G] for x in G]
    obs=[[int(x==y)*defect(x) for y in G] for x in G]
    cases=0
    for q,h,m in product([4,16,64],[2,3,5,11],[1,2,4]):
        # Central one-link walk in each of four independent columns.
        walk=[[q**(2-defect(mul(inv(x),y))) for y in G] for x in G]
        kinetic=power(walk,4)
        fine=mm(face,kinetic)
        coarse=mm(power(face,h),power(kinetic,h))
        check(mm(proj,fine)==mm(fine,proj),"commutation")
        z=tr_word(proj,power(fine,h*m))
        zh=tr_word(proj,power(coarse,m))
        rooted=tr_word(ident8,power(coarse,m))
        check(z<zh<rooted,"grouping or root monotonicity")
        means=[]
        for j in range(h):
            z1=tr_word(proj,power(face,h),power(kinetic,j),obs,
                       power(kinetic,h-j),power(coarse,m-1))
            means.append(Fraction(z1,zh))
        penalty=m*(sum(means)-h*means[0])
        check(penalty>0 and log(float(Fraction(zh,z)))<=log(2)*float(penalty)+1e-12,
              "relative entropy comparison")
        cases+=1
    print("Q8 grouped periods, projection and Jensen",cases)
    print("all tests passed")

if __name__=='__main__':
    test()
