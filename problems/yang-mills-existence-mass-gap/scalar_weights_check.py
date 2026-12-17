#!/usr/bin/env python3
"""Exact finite checks of scalar-weights.tex. Uses rational mass shells."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def check(value, name):
    if not value:
        raise AssertionError(name)


metric = (1,-1,-1,-1)


def dot(p,q):
    return sum(s*a*b for s,a,b in zip(metric,p,q))


def form(p,q,m2,a=Q(1,3),b=Q(-2,3)):
    # Arguments are lowered momenta. The last term enforces conservation.
    return tuple(tuple(a*(p[i]*p[j]+q[i]*q[j]) + b*(p[i]*q[j]+q[i]*p[j])
                       - int(i==j)*metric[i]*(a+b)*(dot(p,q)+m2)
                       for j in range(4)) for i in range(4))


def charges():
    data = [(0,[(3,1,2,2),(5,-3,4,0),(1,0,0,1)]),
            (1,[(2,1,1,1),(3,2,0,-2),(5,2,2,4)]),
            (9,[(3,0,0,0),(5,0,4,0),(7,-2,6,0)])]
    seen=0
    for m2, points in data:
        for p,q in product(points,repeat=2):
            check(dot(p,p)==dot(q,q)==m2,'mass shell')
            for sign in (1,-1):
                v=tuple(sign*x for x in q)
                F=form(p,v,m2)
                check(sum(metric[i]*F[i][i] for i in range(4))==2*m2,'trace')
                for j in range(4):
                    check(sum(metric[i]*(p[i]+v[i])*F[i][j] for i in range(4))==0,
                          'conservation')
                if sign==-1 and p==q:
                    for i,j in product(range(4),repeat=2):
                        check(F[i][j]==2*p[i]*p[j],'forward charge')
                seen+=1
        p,q=points[:2]
        F=form(p,q,m2,0,-1)
        check(sum(metric[i]*F[i][i] for i in range(4))!=2*m2,
              'missing improvement undetected')
        p=points[0]
        F=form(p,tuple(-x for x in p),m2,Q(1,4),Q(-1,2))
        check(F[0][0]!=2*p[0]**2,'incorrect normalization undetected')
    return seen


def occupation():
    for k in product(range(6),repeat=4):
        n=sum(k)
        for j in range(5):
            choices=0
            for word in product(range(4),repeat=j):
                count=list(k)
                weight=1
                for i in word:
                    weight*=count[i]
                    count[i]-=1
                choices+=weight
            check(choices==prod(n-x for x in range(j)),'normal ordering')


def scales():
    for E,L in product([Q(1,4),Q(1),Q(2),Q(13,5),Q(31)],repeat=2):
        check(E**12*(E**2/L**2)**2/E**16==L**-4,'annular powers')
        check((E+2*L)**5<=16*E**5+512*L**5,'logarithmic weights')
    # A packet boosted toward minus e1: null contraction gains e^(2y).
    for z in range(2,35):
        c, s=Q(z*z+1,2*z),Q(z*z-1,2*z)
        check(c*c-s*s==1 and c-s==Q(1,z),'boost')
        check((c-s)**-4*z**2==z**6,'cap count')


if __name__ == '__main__':
    print('PASS:',charges(),'mass-shell and crossed pairs, with two negative controls')
    occupation()
    scales()
    print('PASS: 1296 occupation lists, two-scale powers, boost and cap factors')
