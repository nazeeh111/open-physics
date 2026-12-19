"""Finite independent controls for the slab and shifted heat trace estimates.

Run with python3 -ISB relative_thermal_check.py.  The transfer check
uses a small positive spin kernel, not a continuum gauge trajectory.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod


def ceiling(x):
    return -((-x.numerator)//x.denominator)


def enclose(x, p, q, m):
    # Prove the pair of integer inequalities after bisection.
    lhs = m**q * x.numerator**p
    d = x.denominator**p
    hi = m
    while (hi**q)*d <= lhs:
        hi *= 2
    lo = 0
    while hi - lo > 1:
        mid = (lo+hi)//2
        if (mid**q)*d <= lhs:
            lo = mid
        else:
            hi = mid
    assert lo**q*d <= lhs < hi**q*d
    return F(lo,m),F(hi,m)


def rational_sign():
    a,c,n,m = F(7,30),F(59,90),256,2**74

    def data(x):
        r = (1-x*x)/(1+x*x)
        t = F(1,2)-a/(F(1,2)+r)+c*r
        d = t*t + (2*c*x/(1+x*x))**2
        return r,t,d,enclose(1/d,11,18,m)

    pts = [data(F(j,n)) for j in range(n+1)]
    u = v = 0
    for i in range(n):
        l,r = F(i,n),F(i+1,n)
        r0,t0,d0,x0 = pts[i]
        r1,t1,d1,x1 = pts[i+1]
        assert r0>r1 and t0>t1 and 1>=d0>d1>0
        blo = 2*(c+4*a/(3+6*r0))/(1+r*r)
        bhi = 2*(c+4*a/(3+6*r1))/(1+l*l)
        chi = bhi*(1+t0)-4*c*c/(1+r*r)**2
        jhi = (x1[1]-1)/(1-d1)
        assert chi>=0 and jhi>0 and bhi>=blo>0
        bracket = chi*jhi-blo*x0[0]
        u += ceiling(m*max((1-l*l)*bracket,(1-r*r)*bracket)/2)
        s = F(1,2)-a/(2*(1/(r*r)-F(3,4)))
        v += ceiling(m*(enclose(1/s,2,9,m)[1]-1))
    assert (u,v)==(-1157081092719007453748022,1136224682868781891266965)
    assert (u+v)*250 < -n*m


def exchange_sign():
    n,m = 1024,2**48
    a,c = F(71,256),F(439,512)
    def data(x):
        s=x*x
        q=a/2 + 2*c/(1+s)
        u=1-s*q
        w=2*c*x/(1+s)
        assert u == F(9,32)-a*(1+s)/2+c*(1-s)/(1+s)
        return q,u,w
    first = last = 0
    for j in range(n):
        l,v=F(j,n),F(j+1,n)
        ql,ul,wl=data(l)
        qv,uv,wv=data(v)
        assert ql>=qv and ul>uv>0 and 0<=wl<wv
        p=ql*(enclose(1/uv,1,24,m)[1]-1)/(1-uv)
        if j>0:
            t=ul/wl*enclose(1/wl,1,24,m)[1]-1
            p=min(p,max(t/l**2,t/v**2))
        s=F(9,32)-a*v*v
        first+=ceiling(m*max((1-l*l)*p,(1-v*v)*p)/2)
        last+=ceiling(m*(enclose(1/s,1,24,m)[1]-1))
    assert (first,last)==(-23539659575275578,23272235979864735)
    assert (first+last)*2000 < -n*m


def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def trace(a):
    return sum(row[i] for i,row in enumerate(a))


def det(a):
    if len(a)==1:
        return a[0][0]
    return sum((-1)**j*v*det([row[:j]+row[j+1:] for row in a[1:]])
               for j,v in enumerate(a[0]))


def pos(a):
    idx = range(len(a))
    assert all(a[i][j]==a[j][i] for i,j in product(idx,repeat=2))
    for k in range(1,len(a)+1):
        for rows in combinations(idx,k):
            assert det([[a[i][j] for j in rows] for i in rows])>=0


def gram_tests():
    # Real rank-one patch reductions.  Off-diagonal entries can be negative.
    def rho(a,b):
        return [[F(i*j,a*a+b*b) for j in (a,b)] for i in (a,b)]
    rs = [rho(*x) for x in [(1,0),(0,1),(1,1),(2,1)]]
    assert matmul(rs[0],rs[2])!=matmul(rs[2],rs[0])
    idx=range(4)
    eps=F(1,101)
    signs=set()
    for weight in product((1,20),repeat=4):
        p=[F(w,sum(weight)) for w in weight]
        w=[[(1-eps)*sum(p[k]*rs[k][i][j] for k in idx)+eps*F(i==j,2)
            for j in range(2)] for i in range(2)]
        d=det(w)
        assert d>0
        inv=[[w[1][1]/d,-w[0][1]/d],[-w[1][0]/d,w[0][0]/d]]
        g=[[trace(matmul(matmul(s,inv),t)) for s in rs] for t in rs]
        assert g[0][1]==0
        for i,j in product(idx,repeat=2):
            # Fidelity times the common dominance bound.
            assert g[i][j]**2 <= (2/eps)**2*trace(matmul(rs[i],rs[j]))
            signs.add((g[i][j]>0)-(g[i][j]<0))
        pos([[g[i][j]-1 for j in idx] for i in idx])
        pos([[(1/((1-eps)*p[i]) if i==j else 0)-g[i][j]
              for j in idx] for i in idx])
    assert signs=={-1,0,1}
    # The other sandwich pairing destroys support orthogonality.
    q=[[2,1],[1,2]]
    assert trace(matmul(matmul(matmul(rs[0],q),rs[1]),q))==1


def slab_tests():
    # Two sites in x and s, six in y. A single-row operation acts on
    # the four states at s=0, y=0. Adjacent equal spins have weight 4.
    # All square roots of edge weights here are integers.
    states=list(product((0,1),repeat=2))
    slices=list(product(range(4),repeat=2))
    half=[[prod(2 if x==y else 1 for x,y in zip(u,v)) for v in states] for u in states]
    edges=[[v*v for v in row] for row in half]
    ring=[4 if u[0]==u[1] else 1 for u in states]
    mirror=[states.index(tuple(reversed(v))) for v in states]

    def rowhalf(u,v,shift):
        return ring[u]*ring[v]*half[u][v]*half[v][mirror[u] if shift else u]

    def transfer(shift):
        return [[rowhalf(u,v,shift)*rowhalf(m,n,shift)*edges[u][m]*edges[v][n]
                 for m,n in slices] for u,v in slices]

    def powers(g):
        r=matmul(g,g)
        t=matmul(r,r)
        return r,t,trace(matmul(t,r)),trace(matmul(t,t))

    norms=powers(transfer(False))
    for shift in (False,True):
        g=transfer(shift)
        g2,g4,z,z8=powers(g)
        assert z8**3<=z**4
        # Open middle strip with incoming label u and outgoing label w.
        # Form a separate two-boundary matrix for each matrix unit.
        strips={}
        for u,w in product(range(4),repeat=2):
            strip=[]
            for l,m in slices:
                vals=[]
                for j,k in slices:
                    ext=rowhalf(l,m,shift)*rowhalf(j,k,shift)
                    ext*=half[l][u]*half[l][w]*half[j][u]*half[j][w]
                    ext*=ring[u]*ring[w]
                    vals.append(ext*sum(edges[m][v]*edges[k][v]*ring[v]**2
                                   *edges[w][v]*edges[v][mirror[u] if shift else u]
                                   for v in range(4)))
                strip.append(vals)
            strips[u,w]=strip
        for n,perm in enumerate(permutations(range(4))):
            signs=(1,1,1,1) if n==0 else (1,-1,1,(-1)**n)
            M=[[sum(signs[i]*strips[i,w][r][s] for i,w in enumerate(perm))
                for s in range(16)] for r in range(16)]
            if n==0:
                assert M==g2
            m2=sum(x*x for row in M for x in row)
            inserted=trace(matmul(M,g4))
            assert m2<=trace(norms[1])
            assert inserted**2<=m2*z8
            assert inserted**6<=trace(norms[1])**3*z**4


if __name__=="__main__":
    rational_sign()
    exchange_sign()
    gram_tests()
    slab_tests()
    print("256 radial intervals and 1024 exchange intervals verified")
    print("16 noncommuting Gram tests, 48 transverse strip contractions")
    print("Finite arithmetic and positive spin-transfer diagnostics only")
