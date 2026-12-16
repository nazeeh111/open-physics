"""Finite controls for small-curvature and torus reviews, stdlib only."""
from fractions import Fraction as Q
from itertools import product
from math import ceil

def add(a,b):
    return tuple(x+y for x,y in zip(a,b))
def scale(a,t):
    return tuple(x*t for x in a)
def unit(i,d):
    return tuple(int(j==i) for j in range(d))

def qmu(g,h):
    sign,i=g
    other,j=h
    if i==0 or j==0:
        return sign*other,max(i,j)
    if i==j:
        return -sign*other,0
    return sign*other*(1 if (i,j) in ((1,2),(2,3),(3,1)) else -1),6-i-j
def inv(g):
    return g if g[1]==0 else (-g[0],g[1])
def beacon(x):
    return (-1 if (x[0]+x[-1])%3==0 else 1, (sum((i+1)*z*z for i,z in enumerate(x))+x[-1])%4)
def decks():
    checks=bad=0
    for d,H in product((2,3,4,5),(3,4,7)):
        for x in product((-1,1),repeat=d):
            for i,j in product(range(d),repeat=2):
                if i==j:
                    continue
                y=add(x,scale(unit(i,d),H))
                z=add(x,scale(unit(j,d),H))
                t=add(y,scale(unit(j,d),H))
                g=lambda a,b:qmu(inv(beacon(a)),beacon(b))
                assert qmu(g(x,y),g(y,t))==qmu(g(x,z),g(z,t))
                checks+=1
                bad+=qmu(g(x,y),g(y,t))!=qmu(g(x,z),g(x,y))
    assert bad
    return checks,bad

def wedges():
    # If D_i = scalar frequency alpha_i, check
    # sum_(i<j)|D_i w_j - D_j w_i|^2+|D^*w|^2 = |D|^2 |w|^2.
    checks=bad=0
    for d in (2,3,4):
        for a in product((0,-2,-1+1j),repeat=d):
            if not any(a):
                continue
            for w in product((1,2j,1-1j),repeat=d):
                norm=lambda z:z.real*z.real+z.imag*z.imag
                curl=sum(norm(a[i]*w[j]-a[j]*w[i]) for i in range(d) for j in range(i))
                rhs=sum(map(norm,a))*sum(map(norm,w))
                assert curl+norm(sum(u.conjugate()*v for u,v in zip(a,w)))==rhs
                checks+=1
                bad+=curl+norm(sum(u*v for u,v in zip(a,w)))!=rhs
    assert bad
    return checks,bad

def root():
    paths=wrap=bad=0
    for H in range(2,11):
        for d in (2,3,4):
            for u in (1,2,4,8):
                if u>H:
                    continue
                for i,a in product(range(d),product(range(H),repeat=d)):
                    along=list(a)
                    along[i]+=u
                    target=tuple(x%H for x in along)
                    blocks=[(r,b) for r,b in enumerate(a)]
                    rect=[]
                    # Move the new positive block to its coordinate.
                    for r in range(d-1,i,-1):
                        rect.append((a[r],u))
                    blocks[i]=(i,a[i]+u)
                    if a[i]+u>=H:
                        wrap+=1
                        for r in range(i-1,-1,-1):
                            rect.append((a[r],H))
                        blocks[i]=(i,a[i]+u-H)
                        bad+=(a[i]+u==H)
                    assert tuple(b for r,b in blocks)==target
                    assert len(rect)<d
                    paths+=1
    assert bad
    return paths,wrap,bad

def tubes():
    cases=overshoot=0
    for Jroot,x in product(range(1,64),range(65)):
        sigma=Q(1,Jroot)
        length=Q(x,32)
        m=1+ceil((length/sigma)**2)
        h=sigma**2/m
        assert (length/m)**2<=h<=sigma**2
        assert m<=2+length**2/sigma**2
        overshoot+=length**2>sigma**2
        cases+=1
    assert overshoot
    return cases,overshoot

def labels():
    # On Z_q take chordal separation as unit. Measured cost for
    # neighboring good endpoints must pay for unequal labels.
    bounds=0
    for d,H in product((2,3),(4,6,8)):
        sites=list(product(range(H),repeat=d))
        for q in (2,3,5):
            for a,b in product(range(1,6),repeat=2):
                label={x:sum((i+a)*z for i,z in enumerate(x))%q for x in sites}
                ex={x for x in sites if sum(x)%b==0}
                full=edges=0
                for x,i in product(sites,range(d)):
                    y=tuple(r%H for r in add(x,unit(i,d)))
                    if x in ex or y in ex or label[x]!=label[y]:
                        full+=1
                    if x not in ex and y not in ex and label[x]!=label[y]:
                        edges+=1
                assert full<=2*d*len(ex)+edges
                bounds+=1
    return bounds

if __name__=='__main__':
    print("shifted deck identities, failures ignoring shift",*decks())
    print("normal wedge identities, failures missing conjugation",*wedges())
    print("root paths, wraps, missed equality cases",*root())
    print("tube schedules, failures omitting subdivisions",*tubes())
    print("periodic label costs",labels())
