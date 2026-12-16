#!/usr/bin/env python3
"""Exact bridge splitting checks plus a numerical circle rotation control."""
from fractions import Fraction as R
from math import exp,log,cos,pi

def check(q):
    s = (0,1,2)
    v = (R(2,3),R(2,3),R(1,3))
    a = ((0,1),(1,),(0,))
    def P(n,i,j):
        return (i==j)*q**n+(1-q**n)*v[i]*v[j]
    assert all(sum(P(1,i,k)*P(1,k,j) for k in s)==P(2,i,j) for i in s for j in s)
    count = wrong = 0
    for G in a:
        bad = [i for i in s if i not in G]
        def first(i,h):
            if i in G:
                return [(0,i,R(1))]
            x = {j:R(j==i) for j in bad}
            hits = []
            for t in range(1,h+1):
                p = {j:sum(x[l]*P(1,l,j) for l in bad) for j in s}
                hits.extend((t,j,p[j]) for j in G)
                x={j:p[j] for j in bad}
            return hits
        for h in range(1,4):
            U = {i:first(i,h) for i in s}
            for n in range(2*h+2,2*h+7):
                lo = min(P(t,i,j) for t in range(n-2*h,n+1) for i in G for j in G)
                hi = max(P(t,i,j) for t in range(n-2*h,n+1) for i in G for j in G)
                for i in s:
                    for j in s:
                        w = sum(p*P(n-u-v0,x,y)*t for u,x,p in U[i] for v0,y,t in U[j])
                        z = sum(p for _,_,p in U[i])*sum(t for _,_,t in U[j])
                        assert lo*z<=w<=hi*z and w<=P(n,i,j)
                        # Independent dynamic program with two flags.
                        f={(i,i in G,False):R(1)}
                        for t in range(1,n+1):
                            g={}
                            for (x,b,c),u in f.items():
                                for y in s:
                                    key=(y,b or (t<=h and y in G),c or (t>=n-h and y in G))
                                    g[key]=g.get(key,R(0))+u*P(1,x,y)
                            f=g
                        assert f.get((j,True,True),0)==w
                        assert sum(t for (x,b,c),t in f.items() if x==j)==P(n,i,j)
                        if w != sum(p*P(n,x,y)*t for u,x,p in U[i] for v0,y,t in U[j]):
                            wrong+=1
                        count+=1
    return count,wrong

def circle():
    count=0
    M=64
    for beta in (0.25,1.,2.,3.5):
        row=[exp(beta*cos(2*pi*k/M)) for k in range(M)]
        row=[x/sum(row) for x in row]
        y=row[:]
        for m in range(1,15):
            assert min(y)>0
            for j,w in enumerate(y):
                theta = 2*pi*min(j,M-j)/M
                assert log(y[0]/w) <= beta*theta*theta/(2*m)+1e-11
                count+=1
            y=[sum(y[l]*row[(j-l)%M] for l in range(M)) for j in range(M)]
    return count

if __name__=='__main__':
    print("Exact bridge decompositions, wrong middle lengths:",*map(sum,zip(*(check(q) for q in (R(1,3),R(1,2))))))
    print("Numerical U(1) rotation budgets:",circle())
