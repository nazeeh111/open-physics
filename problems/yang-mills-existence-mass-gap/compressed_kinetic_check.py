#!/usr/bin/env python3
"""Exact finite tests for conditional product and orbit-projected comparisons."""
from fractions import Fraction as R
from itertools import product

S = tuple(product((-1,1),repeat=2))
def orbit(y):
    return y[0]*y[1]
def flip(y):
    return (-y[0],-y[1])
def laws(j):
    return {x:R(6+j*orbit(x),24) for x in S}

def check(a):
    alpha = a**-4
    z = a**-2
    bound = (1-z)/(1+z)
    def k(x,y):
        return a**(-2+x[0]*y[0]+x[1]*y[1])
    def kp(x,y):
        return (k(x,y)+k(x,flip(y)))/2
    assert all(z<=kp(x,y)<=1 for x,y in product(S,repeat=2))
    def rho2(n,m):
        h = {(i,j):sum(n[x]*m[y]*k(x,y) for x,y in product(S,repeat=2) if orbit(x)==i and orbit(y)==j) for i,j in S}
        q,r,s,t = [h[p] for p in S]
        return (q*t-r*s)**2/((q+r)*(q+s)*(s+t)*(r+t))
    row = dist = cond = frame = 0
    for j,l in product((-3,1,4), repeat=2):
        n,m = laws(j),laws(l)
        for x in S:
            p = {y:kp(x,y)*n[y] for y in S}
            q = {y:kp((1,-1),y)*n[y] for y in S}
            assert sum(abs(p[y]/sum(p.values())-q[y]/sum(q.values())) for y in S)/2<=bound
            row += 1
            def w(y,u):
                return (x[0]-2*y[1]+x[1]*orbit(y)+3*u[0]+2*orbit(u))**2
            plain = sum(w(y,u)*n[y]*m[u] for y,u in product(S,repeat=2))
            weighted = sum(w(y,u)*n[y]*m[u]*k(x,y)*k(x,u) for y,u in product(S,repeat=2))
            projected = sum(w(y,u)*n[y]*m[u]*kp(x,y)*kp(x,u) for y,u in product(S,repeat=2))
            assert weighted>=alpha*z*plain/3 and projected>=z*z*plain
            cond += 1
        for t in (-3,2):
            v = laws(t)
            a2,b2 = rho2(v,n),rho2(v,m)
            assert max(a2,b2)<=bound**2
            schur = 1/(1+a2/(1-a2)+b2/(1-b2))
            assert schur>=2*z/(1+z*z)
            dist += 1
        # Two incoming frames at fixed orbits. One central frame cancels.
        x,y,u = (1,1),(1,j//abs(j)),(-1,l//abs(l))
        rot = (lambda v: v, flip)
        for L,Rt in product(range(2),repeat=2):
            mass = sum(k(rot[b](x),rot[L^b](y))*k(rot[b](x),rot[Rt^b](u)) for b in range(2))/8
            assert mass==k(x,rot[L](y))*k(x,rot[Rt](u))/4
            frame += 1
    return row,dist,cond,frame

if __name__=='__main__':
    print("Projected rows, central Schur bounds, conditional derivative comparisons, independent relative-frame laws:", *map(sum,zip(*(check(a) for a in (R(5,4),R(3,2),R(2),R(3))))))
