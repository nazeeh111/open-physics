"""Exact controls for the local Maxwell paper, using only the standard library.

Use a two-coordinate periodic section to verify the tensor identities.
The determinant test is on the eight edges of an actual four-dimensional
Dirichlet cube of side two. These are algebra checks, not Wilson sampling.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random

rng = Random(31112026)
sites = [(x,y) for x in range(3) for y in range(4)]
edges = [(x,i) for x in sites for i in (0,1)]
zero = (0,0,0)

def neigh(x,i,j=1):
    return ((x[0]+(i==0)*j)%3,(x[1]+(i==1)*j)%4)

def scalar(a,v):
    return tuple(a*t for t in v)

def add(*v):
    return tuple(sum(t) for t in zip(*v))

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def cross(x,y):
    return tuple(x[(j+1)%3]*y[(j+2)%3]-x[(j+2)%3]*y[(j+1)%3] for j in range(3))

def field(index,scale=1):
    return {x:tuple(scale*rng.randint(-3,3) for _ in range(3)) for x in index}

def plus(*fields):
    return {x:add(*(f[x] for f in fields)) for x in fields[0]}

def times(s,f):
    return {x:scalar(s,f[x]) for x in f}

def pair(f,g):
    return sum(dot(f[x],g[x]) for x in f)

def face(x):
    return (((x,0),1),((neigh(x,0),1),1),((neigh(x,1),0),-1),((x,1),-1))

def curl(a):
    return {x:add(*(scalar(s,a[e]) for e,s in face(x))) for x in sites}

def adjoint(y):
    z={e:zero for e in edges}
    for x in sites:
        for e,s in face(x):
            z[e]=add(z[e],scalar(s,y[x]))
    return z

def divergence(a):
    return {x:add(*(add(a[neigh(x,i,-1),i],scalar(-1,a[x,i])) for i in (0,1))) for x in sites}

def shift(z,i,j):
    if len(z)==len(sites):
        return {x:z[neigh(x,i,j)] for x in sites}
    return {(x,d):z[neigh(x,i,j),d] for x,d in edges}

def laplace(z):
    return plus(times(4,z),*(times(-1,shift(z,i,j)) for i in (0,1) for j in (-1,1)))

def green(z):
    return plus(times(3,z),shift(z,0,1),shift(z,0,-1))

def smooth(z):
    return plus(z,times(-1,laplace(green(z))))

def twice(z):
    return plus(times(2,smooth(z)),times(-1,smooth(smooth(z))))

def cubic(a,w):
    # Ordered cross products = one half the su(2) bracket.
    out={}
    for x in sites:
        h=face(x)
        out[x]=add(*(scalar(s*t,cross(a[e],w[f])) for i,(e,s) in enumerate(h)
                     for f,t in h[i+1:]))
    return out

def prime(a,w):
    return plus(cubic(a,w),cubic(w,a))

def prime_star(a,y):
    out={e:zero for e in edges}
    for x in sites:
        h=face(x)
        for i,(e,s) in enumerate(h):
            for f,t in h[i+1:]:
                out[e]=add(out[e],scalar(s*t,cross(a[f],y[x])))
                out[f]=add(out[f],scalar(s*t,cross(y[x],a[e])))
    return out

def quartic_hess(a,w):
    return {e:add(scalar(4*dot(a[e],a[e]),w[e]),scalar(8*dot(a[e],w[e]),a[e])) for e in a}

def dg2(z):
    return adjoint(curl(green(green(z))))

def identity(a,w):
    d=curl(a)
    p=prime(a,w)
    t=prime_star(a,curl(w))
    h=quartic_hess(a,w)
    assert pair(w,prime_star(a,d))==pair(d,p)
    assert pair(a,t)==2*pair(cubic(a,a),curl(w))
    quartic=sum(4*dot(a[e],a[e])*dot(a[e],w[e]) for e in edges)
    assert 3*quartic==pair(a,h)
    terms=(adjoint(green(p)),times(Q(1,2),dg2(t)),times(Q(1,3),dg2(h)))
    v=plus(w,*terms)
    assert divergence(v)==divergence(w)
    vprime=pair(d,curl(w))+pair(d,p)+pair(cubic(a,a),curl(w))+quartic
    right=pair(smooth(d),p)+Q(1,2)*pair(twice(a),t)+Q(1,3)*pair(twice(a),h)
    gap=vprime-pair(d,curl(v))-right
    return gap,[gap+pair(d,curl(s)) for s in terms]

def maxwell():
    samples=omitted=divergent=0
    for _ in range(60):
        a=adjoint(field(sites))
        w=field(edges,6)
        assert all(v==zero for v in divergence(a).values())
        gap,wrong=identity(a,w)
        assert gap==0
        omitted+=sum(z!=0 for z in wrong)
        divergent+=identity(field(edges),w)[0]!=0
        samples+=1
    assert omitted>150 and divergent>50
    print("Maxwell identities, omitted terms detected, unconstrained failures",
          samples,omitted,divergent)

def determinant(matrix):
    # Bareiss elimination with row pivots.
    a=[list(r) for r in matrix]
    sign=last=1
    for i in range(len(a)-1):
        p=next((j for j in range(i,len(a)) if a[j][i]),None)
        if p is None:
            return 0
        if p!=i:
            a[i],a[p]=a[p],a[i]
            sign=-sign
        for j in range(i+1,len(a)):
            for k in range(i+1,len(a)):
                y=a[i][i]*a[j][k]-a[j][i]*a[i][k]
                a[j][k],residue=divmod(y,last)
                assert residue==0
        last=a[i][i]
    return sign*a[-1][-1]

def dirichlet():
    # d is the signed column repeated in the three su(2) directions.
    signs=[-1]*4+[1]*4
    K=[[int(i==j)-int(i//3==7 and (i-j)%3==0)*signs[j//3]
        for j in range(21)] for i in range(24)]
    gram=[[dot(col1,col2) for col1 in zip(*K)] for col2 in zip(*K)]
    assert determinant(gram)==8**3
    matches=broken=0
    for _ in range(70):
        blocks=[]
        for e in range(8):
            u,v,w=(rng.randint(-5,5) for _ in range(3))
            d=signs[e]
            blocks.append([[d,-w,v],[w,d,-u],[-v,u,d]])
        all_rows=[K[i]+blocks[i//3][i%3] for i in range(24)]
        gauge=[[sum(signs[e]*blocks[e][i][j] for e in range(8)) for j in range(3)]
               for i in range(3)]
        assert abs(determinant(all_rows))==abs(determinant(gauge))
        assert sum(gauge[i][i] for i in range(3))==24
        wrong=[[sum(blocks[e][i][j] for e in range(8)) for j in range(3)] for i in range(3)]
        broken+=abs(determinant(all_rows))!=abs(determinant(wrong))
        matches+=1
    print("Dirichlet determinants, missing incidence signs detected",matches,broken)

def scales():
    n=0
    for i in range(1,601):
        mu=Q(i,1400)
        if mu>=Q(3,7):
            continue
        nu=(max(mu,Q(7,2)*mu-1)+min(Q(1,2),Q(3,2)*mu))/2
        assert mu<nu<Q(1,2) and nu<=Q(3,2)*mu and Q(7,2)*mu<=1+nu
        target=Q(1,2)+3*mu
        costs=[1+2*mu,Q(3,2)+nu-mu/2,2,2-mu/2,2,Q(3,2)+mu]
        assert min(costs)>=target
        n+=1
    assert Q(7,2)*Q(3,7)-1==Q(1,2)
    print("strict interior scale choices and excluded endpoint",n,Q(3,7))

def schedules():
    checks=0
    for j in range(4,40):
        s=2**(2*j)
        width=2**(j-4)
        for t in range(j-3):
            v=2**t
            assert Q(v*v,s)<=Q(1,4**(j-4-t))
            assert Q(1,v)==Q(1,2**t)
            assert v<=width
            for p in range(j-3):
                assert Q(v*2**p,s)<=Q(1,2**(2*(j-4)-t-p))
                checks+=1
    print("two-coordinate relative schedules",checks)
if __name__=="__main__":
    maxwell()
    dirichlet()
    scales()
    schedules()
