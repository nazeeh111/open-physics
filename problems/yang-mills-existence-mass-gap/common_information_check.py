#!/usr/bin/env python3
"""Exact finite controls for Common information of alternating links.

No external dependencies. The group enumeration checks the algebra of
centering successful rectangles. Integer and rational controls exercise
the volume inequality, nested factor decomposition, and window tests.
These are not simulations of an infrared mass or a full formal proof.
"""
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, prod


def rectangles(abelian):
    if abelian:
        G = list(range(6))
        def mul(a,b):
            return (a+b)%6
    else:
        G = list(permutations(range(3)))
        def mul(a,b):
            return tuple(a[b[i]] for i in range(3))
    one = G[0]
    inv = {g:next(h for h in G if mul(g,h)==one) for g in G}
    pairs = list(product(G,repeat=2))
    def success(x,y):
        return mul(mul(x[0],y[0]),mul(x[1],y[1]))==one
    neighborhoods = {x:[y for y in pairs if success(x,y)] for x in pairs}
    checked = maximum = 0
    for x0 in pairs:
        a0,c0 = x0
        for mask in range(1,1<<6):
            ys = [v for j,v in enumerate(neighborhoods[x0]) if (mask>>j)&1]
            xs = [x for x in pairs if all(success(x,y) for y in ys)]
            b0,d0 = ys[0]
            ab = mul(a0,b0)
            abc = mul(ab,c0)
            assert mul(abc,d0)==one
            for a,c in xs:
                p = mul(a,inv[a0])
                r = mul(mul(ab,c),inv[abc])
                assert mul(p,r)==one
                for b,d in ys:
                    q = mul(mul(a0,b),inv[ab])
                    s = mul(abc,d)
                    assert mul(q,s)==one
                    assert mul(p,q)==mul(q,p)
            maximum = max(maximum,len(xs)*len(ys))
            checked += 1
    assert maximum==(36 if abelian else 9)
    print("C6" if abelian else "S3",checked,"rectangles, largest",maximum)


def basis(d,seed):
    # A rational Householder matrix, returned by columns.
    x = [(seed+3*i*i+7*i)%11-5 for i in range(d)]
    n = sum(y*y for y in x)
    assert n>0
    return [[F(i==j)-F(2*x[i]*x[j],n) for j in range(d)] for i in range(d)]


def bracket(u,v):
    # The Killing normalization of su(2) or su(2) + su(2).
    result = F(0)
    for i in range(0,len(u),3):
        x,y,z = u[i:i+3]
        a,b,c = v[i:i+3]
        result += ((y*c-z*b)**2+(z*a-x*c)**2+(x*b-y*a)**2)/2
    return result


def axes():
    count = 0
    for d in (3,6):
        for r,s in product(range(8),repeat=2):
            m = [[bracket(u,v) for v in basis(d,s)] for u in basis(d,r)]
            assert all(sum(row)==1 for row in m)
            assert all(sum(col)==1 for col in zip(*m))
            for seed in range(5):
                x = [F((3*i+seed)%13+1,(4*i+2)%11+1) for i in range(d)]
                y = [F((5*i+seed)%17+1,(7*i+3)%13+1) for i in range(d)]
                t = max(x[i]*y[j]*m[i][j] for i,j in product(range(d),repeat=2))
                assert prod(x)*prod(y) <= (d*t)**d
                count += 1
    print("Killing-form determinant inequalities",count)


def cells():
    # Positive factors overlap at coordinate 1. The function at each
    # resolution is the lower envelope on nested dyadic cells.
    def f(u,v,w):
        return 1+(2*u+v*v+3*w)%11
    def g(u,v,w):
        return 2+(3*u*u+v+5*w)%13
    def cell(x,k):
        r = 1<<(3-k)
        return range((x//r)*r,(x//r+1)*r)
    def increments(form,u,v,w):
        prev=0
        out=[]
        for k in range(4):
            low=min(form(x,y,w) for x in cell(u,k) for y in cell(v,k))
            out.append(low-prev)
            prev=low
        assert min(out)>=0
        return out
    table={}
    wrong={}
    control=0
    for u,v,y,w in product(range(8),range(8),range(8),range(3)):
        p=increments(f,u,v,w)
        q=increments(g,v,y,w)
        mass=0
        for k,l in product(range(4),repeat=2):
            value=p[k]*q[l]
            mass+=value
            key=(k,l,cell(u,k).start,cell(v,max(k,l)).start,cell(y,l).start,w)
            assert table.setdefault(key,value)==value
            bad=(k,l,cell(u,k).start,cell(v,min(k,l)).start,cell(y,l).start,w)
            control+=int(wrong.setdefault(bad,value)!=value)
        assert mass==f(u,v,w)*g(v,y,w)
    assert control>0
    print("nested cell checks",len(table),"wrong-depth failures",control)


def moments():
    # Divide powers modulo shifted Legendre polynomials. Integration
    # is exact up to degree 2n-1 and fails strictly at degree 2n.
    for n in (3,5,9,13,17):
        p = [(-1)**(n-k)*comb(n,k)*comb(n+k,k) for k in range(n+1)]
        for k in range(2*n+1):
            a=[F(0)]*k+[F(1)]
            for i in range(k,n-1,-1):
                c=a[i]/p[-1]
                for j in range(n+1):
                    a[i-n+j]-=c*p[j]
            estimate=sum(x/(i+1) for i,x in enumerate(a[:n]))
            target=F(1,k+1)
            if k<2*n:
                assert estimate==target
            else:
                assert target-estimate==F(1,(2*n+1)*p[-1]**2)
    def covariance(n):
        return F(1,n+1)
    for n in (1,5,19,100,10**6):
        d = covariance(2*n)-2*covariance(2*n+2)+covariance(2*n+4)
        assert d==F(8,(2*n+1)*(2*n+3)*(2*n+5))
        assert 0 < n**3*d < 1
    print("quadrature and second-difference controls passed")


if __name__=="__main__":
    rectangles(True)
    rectangles(False)
    axes()
    cells()
    moments()

