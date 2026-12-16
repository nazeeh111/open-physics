#!/usr/bin/env python3
"""Finite exact tests for Conditional variances and separated action correlations.

Run with python3 wall_variance_check.py. These are incidence, Gaussian and
algebra tests. They do not approximate a continuum Yang--Mills spectrum.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial, prod
from random import Random


def check(cond, what):
    if not cond:
        raise ArithmeticError(what)


def mul(a,b):
    # Signed elements of {1,i,j,k}, numbered 1 through 4.
    i,j = abs(a),abs(b)
    if i==1:
        k=j
    elif j==1:
        k=i
    elif i==j:
        k=-1
    else:
        k=(9-i-j)*(1 if (j-i)%3==1 else -1)
    return k if a*b>0 else -k


def inv(a):
    return a if abs(a)==1 else -a


def tree_checks(side):
    rng=Random(135)
    sites=list(product(*(range(l) for l in side)))
    links=[(x,i) for x in sites for i in range(4) if x[i]+1<side[i]]
    linear={e:rng.randrange(-100,101) for e in links}
    field={e:rng.choice((1,2,3,4,-1,-2,-3,-4)) for e in links}

    def step(x,i):
        return tuple(a+(j==i) for j,a in enumerate(x))

    def path(x,i,j):
        y=tuple(a if k<i else 0 for k,a in enumerate(x))
        out=[]
        for axis in range(i,j):
            for _ in range(x[axis]):
                out.append((y,axis))
                y=step(y,axis)
        return out

    tree=set(e for x in sites for e in path(x,0,4))
    check(len(tree)+1==len(sites),"axial tree")
    check(all(i!=3 or (x,i) in tree for x,i in links),"temporal direction")

    def unitary(path):
        u=1
        for e in path:
            u=mul(u,field[e])
        return u

    def integral(path):
        return sum(linear[e] for e in path)

    cases=0
    for x,i in links:
        if (x,i) in tree:
            continue
        head=step(x,i)
        root=path(x,0,4)
        other=path(head,0,4)
        loop=mul(mul(unitary(root),field[x,i]),inv(unitary(other)))
        prefix=path(x,0,i+1)
        start=tuple(a if k<=i else 0 for k,a in enumerate(x))
        suffix=path(x,i+1,4)
        translated=[(step(y,i),j) for y,j in suffix]
        strip=mul(mul(mul(unitary(suffix),field[x,i]),inv(unitary(translated))),
                  inv(field[start,i]))
        base=unitary(prefix)
        check(loop==mul(mul(base,strip),inv(base)),"noncommutative strip")
        faces=set()
        total=0
        for y,j in suffix:
            faces.add((y,i,j))
            total+=linear[y,j]+linear[step(y,j),i]-linear[step(y,i),j]-linear[y,i]
        check(total==integral(root)+linear[x,i]-integral(other),"signed curl")
        check(len(faces)==len(suffix) and len(suffix)<=sum(side),"distinct faces")
        cases+=1
    return cases


def moment(n):
    return 0 if n%2 else prod(range(1,n,2))


def gaussian_powers():
    cases=0
    # Scalar elementary symmetric chaos at three different variance patterns.
    for n in [2,3,4,5]:
        for weights in [[1]*n,list(range(1,n+1)),[2**j for j in range(n)]]:
            for j in range(1,n+1):
                terms=[tuple(int(i in s) for i in range(n))
                       for s in combinations(range(n),j)]
                counts={(0,)*n:1}
                for p in range(1,7):
                    nxt={}
                    for a,c in counts.items():
                        for t in terms:
                            b=tuple(x+y for x,y in zip(a,t))
                            nxt[b]=nxt.get(b,0)+c
                    counts=nxt
                    if p not in (2,6):
                        continue
                    exact=sum(c*prod(moment(k)*v**(k//2) for k,v in zip(a,weights))
                              for a,c in counts.items())
                    scalar=moment(j*p)*sum(weights)**(j*p//2)
                    check(0<exact*factorial(j)**p<=scalar,"Gaussian pairing bound")
                    cases+=1
    return cases


def transpose(a):
    return list(map(list,zip(*a)))


def mm(a,b):
    cols=transpose(b)
    return [[sum(x*y for x,y in zip(row,col)) for col in cols] for row in a]


def add(a,b):
    return [[u+v for u,v in zip(x,y)] for x,y in zip(a,b)]


def eye(n,scale=1):
    return [[scale*int(i==j) for j in range(n)] for i in range(n)]


def inverse(a):
    n=len(a)
    z=[list(map(Q,x+y)) for x,y in zip(a,eye(n))]
    for j in range(n):
        pivot=z[j][j]
        check(pivot>0,"Gaussian precision")
        z[j]=[x/pivot for x in z[j]]
        for i in range(n):
            if i!=j:
                z[i]=[x-z[i][j]*y for x,y in zip(z[i],z[j])]
    return [row[n:] for row in z]


def trace(a):
    return sum(row[i] for i,row in enumerate(a))


def trace2(a):
    return trace(mm(a,a))


def gram(a):
    return mm(transpose(a),a)


def inner(a,b):
    return sum(x*y for x,y in zip(a,b))


def act(a,v):
    return [inner(row,v) for row in a]


def centered_cov(c,a,u,b,w):
    # Wick evaluation of Cov(z' a z + u' z, z' b z + w' z).
    n=range(len(c))
    terms=sum(a[i][j]*b[k][l]*(c[i][k]*c[j][l]+c[i][l]*c[j][k])
              for i,j,k,l in product(n,repeat=4))
    return terms+inner(u,act(c,w))


def conditional():
    rng=Random(66122)
    cases=0
    for n,tail,tau in product([2,3,4],[1,2],[Q(1,16),Q(1,3),Q(1)]):
        m=n+tail
        def positive():
            return add(eye(m),gram([[rng.randrange(-3,4) for _ in range(m)]
                                     for _ in range(m+1)]))
        p=positive()
        full=add(p,positive())
        k=[row[:n] for row in full[:n]]
        a=[row[:n] for row in p[:n]]
        c=inverse(k)
        invreg=inverse(add(k,eye(n,tau)))
        u=trace2(mm(invreg,a))
        u0=trace2(mm(c,a))
        loss=trace2(mm(inverse(full),p))-u0
        check(0<=loss<=tail,"interlacing loss")
        check(0<=u0-u<=2*tau*trace(invreg),"regularized trace loss")
        d=[rng.randrange(-3,4) for _ in range(n)]
        # For z centered with covariance c, the observable is z'a z/2+d'z.
        # The adjoint divergence is z' k invreg (a z+d)-Tr(invreg a).
        mat=mm(mm(k,invreg),a)
        vec=act(mm(k,invreg),d)
        half=[[Q(x,2) for x in row] for row in a]
        x=trace(mm(mm(invreg,a),mm(c,a)))+inner(d,act(invreg,d))
        check(x>=u,"first score lower")
        check(centered_cov(c,half,d,mat,vec)==x,"adjoint covariance")
        var_div=centered_cov(c,mat,vec,mat,vec)
        check(var_div<=u+x,"second score upper")
        var_a=centered_cov(c,half,d,half,d)
        check(var_a>=x-var_div/4>=u/2,"variance comparison")
        cases+=1
    return cases


def time_partitions():
    cases=0
    for m in range(2,20):
        for r in range(8*m,10*m+1):
            q,extra=divmod(r,m)
            sizes=[m+extra]+[m]*(q-1)
            label=[a for a,l in enumerate(sizes) for _ in range(l)]
            for j in range(r):
                d=min(j,r-j)
                cross=sum(label[x]!=label[(x+j)%r] for x in range(r))
                check(cross==sum(min(d,l) for l in sizes),"cyclic cross count")
                check(2*m*cross>=r*min(d,m),"weight lower")
                cases+=1
    return cases


def exponents():
    # beta power and log(beta) power at the dyadic crossover.
    v0=(Q(2,3),Q(4,3))
    low=((v0[0]-1)/4,v0[1]/4)
    high=(-v0[0]/8,Q(1,2)-v0[1]/8)
    check(low==high==(Q(-1,12),Q(1,3)),"band powers")
    for j in range(100,151):
        v=Q(j,150)
        m=v/4
        check(1-v<=2*m and v/2==2*m,"spatial scale and anisotropy")
        check(-2*m+5*m==4*m-m,"regularization cost")
        check(-v+m+m<=-2*m,"spatial Hessian error")


if __name__=='__main__':
    trees=sum(tree_checks(shape) for shape in [(2,2,2,2),(3,4,2,5),(4,5,6,3)])
    print("axial tree strip and signed curl identities",trees)
    print("odd powers and scalar pairings",gaussian_powers())
    print("regularized conditional Gaussian tests",conditional())
    print("time partition counts",time_partitions())
    exponents()
    print("all scale and finite checks passed")
