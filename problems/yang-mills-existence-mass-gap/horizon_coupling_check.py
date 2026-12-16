#!/usr/bin/env python3
"""Finite exact controls for temporal gauge path, prefix coupling and orbit reset.

The test group is a finite sign group. The continuous Haar differential
inequality and any continuum limit are outside the scope of the test.
"""
from fractions import Fraction as R
from itertools import product
from collections import defaultdict
from math import prod

A = tuple(product((-1, 1), repeat=2))
SIGNS = (-1, 1)
def rot(x, s):
    return tuple(s * b for b in x)
def orbit(x):
    return x[0] * x[1]
def normalize(d):
    den = sum(d.values())
    return {k: a / den for k, a in d.items()}

def check(a, K):
    alpha = a**(-4)
    delta = a**(-2)
    def w(x, y):
        return a**(x[0] * y[0] + x[1] * y[1])
    def f(j, x, y):
        return ((j+2)*x[0]*y[1] + (3-j)*x[1]*y[1] + (j+1)*orbit(y)
                + (4-j)*orbit(x)*orbit(y) - 2*orbit(x))
    def full(z):
        return sum(f(j, z[j], z[j+1]) for j in range(K))
    node = [{x:R(4+j+(2-j)*orbit(x)) for x in A} for j in range(K+1)]
    nu, Q = {}, {}
    for j in range(K, -1, -1):
        mass = {y:node[j][y]*(sum(w(y,u)*nu[j+1][u] for u in A) if j<K else 1) for y in A}
        nu[j] = normalize(mass)
        if j:
            Q[j] = {x:normalize({y:w(x,y)*nu[j][y] for y in A}) for x in A}
        else:
            Q[j] = {None:nu[j]}
    def aw(x, y):
        return sum(w(x,rot(y,s)) for s in SIGNS)/2
    def reset(x, y, j):
        return delta*nu[j][y]*w(x,y)/aw(x,y)
    rows = 0
    missed = 0
    for j in range(1,K+1):
        for x,y in product(A, repeat=2):
            assert aw(x,y)>=1
            assert alpha*nu[j][y] <= Q[j][x][y] <= nu[j][y]/delta
            assert reset(x,y,j)<=min(nu[j][y],Q[j][x][y])
            if delta*nu[j][y]>Q[j][x][y]:
                missed += 1
            rows += 1
    assert missed > 0
    paths = list(product(A,repeat=K+1))
    P = normalize({p:prod(node[i][x] for i,x in enumerate(p))*prod(w(x,y) for x,y in zip(p,p[1:])) for p in paths})
    V = [R(0)]*(K+1)
    score = defaultdict(R)
    for p in paths:
        assert P[p]==nu[0][p[0]]*prod(Q[i][p[i-1]][p[i]] for i in range(1,K+1))
        for j in range(K+1):
            q = [p[:j]+(u,)+p[j+1:] for u in A]
            m = sum(P[z]*full(z) for z in q)/sum(P[z] for z in q)
            V[j] += P[p]*(full(p)-m)**2
        for j in range(K+2):
            score[p[:j]] += P[p]*full(p)
    mass = defaultdict(R)
    for p in paths:
        for j in range(K+2):
            mass[p[:j]] += P[p]
    for p in score:
        score[p] /= mass[p]
    D = [sum(P[p]*(score[p[:i+1]]-score[p[:i]])**2 for p in paths) for i in range(K+1)]
    assert sum(D)==sum(P[p]*(full(p)-score[()])**2 for p in paths)
    npaths = equal = killed = 0
    for i in range(K+1):
        cost = [R(0)]*(K+1)
        end = [R(0)]*(K+1)
        events, diff = defaultdict(R), defaultdict(R)
        def visit(x,y,t,pr,h=1):
            nonlocal npaths,equal,killed
            j = len(x)
            if j==K+1:
                npaths += 1
                key = (x[:i+1],y[i])
                events[key,t] += pr
                diff[key] += pr*(full(x)-full(y))
                val = 0
                for k in range(i,min(t,K+1)):
                    d = full(x[:k+1]+y[k+1:])-full(x[:k]+y[k:])
                    val += d
                    cost[k] += pr*d*d
                if t<=K:
                    d = f(t-1,x[t-1],x[t])-f(t-1,x[t-1],y[t])
                    if d:
                        killed += 1
                    val += d
                    end[t] += pr*d*d
                    if t<K:
                        assert sum(nu[t+1][u]*(f(t,x[t],u)-f(t,y[t],u)) for u in A)==0
                        equal += 1
                assert val==full(x)-full(y)
                return
            if t<=K:
                for u in A:
                    visit(x+(u,),y+(rot(u,h),),t,pr*Q[j][x[-1]][u],h)
                return
            for u,v in product(A, repeat=2):
                res = (Q[j][x[-1]][u]-reset(x[-1],u,j))*(Q[j][y[-1]][v]-reset(y[-1],v,j))/(1-delta)
                assert res>=0
                if res:
                    visit(x+(u,),y+(v,),K+1,pr*res)
                if orbit(u)==orbit(v):
                    fix = reset(x[-1],u,j)*w(y[-1],v)/(2*aw(y[-1],v))
                    visit(x+(u,),y+(v,),j,pr*fix,u[0]*v[0])
        for past in product(A, repeat=i):
            q = Q[i][past[-1] if i else None]
            for u,v in product(A,repeat=2):
                visit(past+(u,),past+(v,),K+1,mass[past]*q[u]*q[v])
        sumsq = R(0)
        for (start,v),d in diff.items():
            y = start[:-1]+(v,)
            baseline = mass[start]*mass[y]/mass[start[:-1]]
            assert d==baseline*(score[start]-score[y])
            sumsq += d*d/baseline
            for j in range(i+1,K+1):
                assert events[(start,v),j]==baseline*delta*(1-delta)**(j-i-1)
            assert events[(start,v),K+1]==baseline*(1-delta)**(K-i)
        assert sumsq==2*D[i]
        for j in range(i,K+1):
            assert cost[j]<=4*a**6*V[j] and end[j]<=4*a**8*V[j]
    assert sum(D)<=32*a**10*sum(V)
    assert killed > 0 and equal > 0
    return npaths, rows, equal, killed, missed

if __name__=='__main__':
    totals = [0]*5
    for a in (R(4,3),R(3,2),R(2)):
        totals = [v+w for v,w in zip(totals,check(a,2))]
    print("Exact sign coupling paths, rows, terminal averages, nonzero terminal terms, failed unaveraged resets:", *totals)
