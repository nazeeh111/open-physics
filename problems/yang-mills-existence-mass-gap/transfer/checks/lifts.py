"""Exact checks of the cochains, filling and time telescoping in lifts.tex.

The charges use cyclic groups of several orders on periodic four-grids.
A test of the cover SU(2) -> SO(3) uses unit quaternions. The tests are
finite. No stochastic domination or assertion on the continuum follows
from enumerating the examples. Python 3.11+, standard library only.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import sqrt
from random import Random

axes=range(4)
zero=(0,)*4

def need(x,why):
    if not x:raise ArithmeticError(why)

def step(x,i,n,s=1):
    return x[:i]+((x[i]+s)%n,)+x[i+1:]

def clean(u,q):
    return {x:v%q for x,v in u.items() if v%q}

def add(*args,q):
    u=defaultdict(int)
    for f in args:
        for x,v in f.items():u[x]+=v
    return clean(u,q)

def scale(f,k,q):
    return clean({x:v*k for x,v in f.items()},q)

def delta(f,n,q):
    # Basis cochain at (x,I). It enters the lower and upper
    # I-faces of a (|I|+1)-cell in each complementary direction.
    u=defaultdict(int)
    for (x,I),v in f.items():
        for i in axes:
            if i in I:continue
            B=tuple(sorted(I+(i,)))
            sign=(-1)**B.index(i)
            u[x,B]-=sign*v
            u[step(x,i,n,-1),B]+=sign*v
    return clean(u,q)

def block(f,L,q):
    out=defaultdict(int)
    for (x,I),v in f.items():
        if any(x[i]%L for i in axes if i not in I):continue
        out[tuple(t//L for t in x),I]+=v
    return clean(out,q)

def randomco(rng,n,k,q,num):
    directions=tuple(combinations(axes,k))
    return clean({(tuple(rng.randrange(n) for _ in axes),rng.choice(directions)):
                  rng.randrange(1,q) for _ in range(num)},q)

def commuting():
    rng=Random(12985473)
    count=0
    for q in (2,3,4,5,6):
        for k in range(4):
            for _ in range(9):
                n,L=27,3
                # Include orientations at seams, also for even moduli.
                f=randomco(rng,n,k,q,58)
                f=add(f,{(zero,tuple(range(k))):1,((n-1,)*4,tuple(range(k))):q-1},q=q)
                g=delta(f,n,q)
                need(not delta(g,n,q),'boundary squared')
                need(block(g,L,q)==delta(block(f,L,q),n//L,q),'subdivision')
                need(block(block(f,L,q),L,q)==block(f,L*L,q),'direct projection')
                count+=1
    print('Periodic cochain comparisons',count,'cyclic orders 2, 3, 4, 5, 6')

def interior():
    # Only inspecting the boundary of the subdivided coarse 3-cell
    # misses both nonzero contributions from the same interior face.
    n,L,q=27,9,3
    x=(4,4,4,0)
    face={(x,(0,1)):1}
    current=delta(face,n,q)
    fine={(p,I):v for (p,I),v in current.items() if I==(0,1,2)}
    need(len(fine)==2 and not block(fine,L,q),'net cancels')
    need(all(block({(p,I):v},L,q) for (p,I),v in fine.items()),'individual contributions')
    need(not block(face,L,q),'boundary-only face test misses interior')
    def sees(f,x):
        b,I=f
        return all(x[i]<=b[i] and b[i]+int(i in I)<=x[i]+L
                   for i in range(3)) and b[3]==x[3] and 3 not in I
    need(all(sees(f,zero) for f in face),'whole three-cell coverage')
    # A closed but non-exact cochain on a torus, with flux one on
    # a 01 slice. Exactness of lift corrections is not required.
    n,L,q=12,3,2
    z={((n-1,n-1,a,b),(0,1)):1 for a,b in product(range(n),repeat=2)}
    Z=block(z,L,q)
    need(not delta(z,n,q) and not delta(Z,n//L,q),'closed projected flux')
    need(len(Z)==16 and sum(t for (y,I),t in Z.items() if y[2:]==(0,0))%q==1,
         'global class retained')
    print('Interior face missed by boundary test, two nonzero contributions cancel, torus flux retained')


def labels():
    rng=Random(85140)
    tests=0
    for q in (2,3,4,5):
        for _ in range(50):
            n=81
            fields=[randomco(rng,n,2,q,15) for _ in range(5)]
            original=[delta(x,n,q) for x in fields]
            field=add(*fields,q=q)
            D={}
            pending=set(range(len(fields)))
            for r in range(3):
                n//=3
                a=randomco(rng,n,1,q,6)
                E=randomco(rng,n,2,q,5)
                field=add(block(field,3,q),delta(a,n,q),E,q=q)
                D=add(block(D,3,q),E,q=q)
                # Remove several labels in one step. Their sum, not a
                # sum of independent support prices, is the new load.
                cleared={i for i in pending if rng.randrange(2) or r==2}
                D=add(D,*(block(fields[i],3**(r+1),q) for i in cleared),q=q)
                pending-=cleared
                outstanding=[block(original[i],3**(r+1),q) for i in pending]
                need(delta(field,n,q)==add(delta(D,n,q),*outstanding,q=q),
                     'terminal labels at every level')
                tests+=1
    n,q=27,3
    t={(zero,(0,1)):1}
    j=delta(t,n,q)
    need(block(j,3,q) and not block(add(j,scale(j,-1,q),q=q),3,q),'opposite charges')
    # A cochain supported at a single vertex can have a nonzero
    # projected sheet and zero projected current.
    sheet=delta({(zero,(0,)):1},n,q)
    need(block(sheet,3,q) and not delta(block(sheet,3,q),9,q),'closed sheet')
    print('Residual-label identities',tests,'opposite cycles and a closed sheet distinguished')

def filling():
    # Independent dual calculation over Z/q. Edges and faces oriented
    # by increasing axes. Cone a cycle to the origin in a box. All
    # boxes index integer points of the dual lattice, without seams.
    def move(x,j,s=1):
        return x[:j]+(x[j]+s,)+x[j+1:]
    def boundary(h,q):
        J=defaultdict(int)
        for (x,i,j),v in h.items():
            J[x,i]+=v
            J[move(x,i),j]+=v
            J[move(x,j),i]-=v
            J[x,j]-=v
        return clean(J,q)
    def collapse(J,q):
        h=defaultdict(int)
        for i in axes:
            nextJ=defaultdict(int)
            for (x,j),v in J.items():
                if i==j:continue
                y=move(x,i,-x[i])
                nextJ[y,j]+=v
                for k in range(x[i]):
                    a,b=sorted((i,j))
                    h[move(y,i,k),a,b]+=v if i<j else -v
            J=clean(nextJ,q)
        need(not J,'cone termination')
        return clean(h,q)
    rng=Random(8321)
    tests=0
    for q in (2,3,4,7):
        for _ in range(50):
            face={}
            for k in range(12):
                i,j=sorted(rng.sample(list(axes),2))
                x=tuple(rng.randrange(4) for _ in axes)
                face[x,i,j]=rng.randrange(1,q)
            J=boundary(face,q)
            h=collapse(J,q)
            need(boundary(h,q)==J,'orientation of cone')
            need(all(max(x)<=4 for x,i,j in h),'locality')
            tests+=1
    print('Dual fills, oriented over four coefficient groups',tests)

def quaternion():
    def mm(x,y):
        a,b,c,d=x
        e,f,g,h=y
        return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
                a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
    def inv(x):
        return (x[0],-x[1],-x[2],-x[3])
    def neg(x):
        return tuple(-z for z in x)
    def unit(x):
        r=sqrt(sum(v*v for v in x))
        return tuple(v/r for v in x)
    rng=Random(732189)
    def perturb():
        return unit((1.,*(rng.uniform(-.005,.005) for _ in range(3))))
    def sign(x):
        need(abs(x[0])>.97,'cover chart')
        return int(x[0]<0)
    def hol(A,B,C,D):return mm(mm(A,B),inv(mm(D,C)))
    n=3
    V=tuple(product(range(n),repeat=4))
    edges=tuple(product(V,axes))
    frames={x:unit(tuple(rng.random()-.5 for _ in axes)) for x in V}
    flips={e:rng.randrange(2) for e in edges}
    ref={}
    for e in edges:
        x,i=e
        z=mm(mm(frames[x],perturb()),inv(frames[step(x,i,n)]))
        ref[e]=neg(z) if flips[e] else z
    copies=[{e:mm(perturb(),ref[e]) for e in edges} for _ in range(2)]
    def defects(X):
        return clean({(x,(i,j)):sign(hol(X[x,i],X[step(x,i,n),j],
                         X[step(x,j,n),i],X[x,j]))
                      for x in V for i,j in combinations(axes,2)},2)
    z=defects(ref)
    d=delta({(x,(i,)):v for (x,i),v in flips.items()},n,2)
    need(z==d and z and not delta(z,n,2),'canonical lifts')
    for t in range(16):
        mixed={e:copies[rng.randrange(2)][e] for e in edges}
        need(defects(mixed)==z,'common reference')
        f={e:rng.randrange(2) for e in edges}
        y=defects({e:neg(mixed[e]) if f[e] else mixed[e] for e in edges})
        d=delta({(x,(i,)):v for (x,i),v in f.items()},n,2)
        need(y==add(z,d,q=2),'change of lift')
    # Three independent unit imaginary quaternions give a central
    # commutator, invisible to ordinary SO(3) face holonomy.
    i,j=(0,1,0,0),(0,0,1,0)
    need(hol(i,j,i,j)==(-1,0,0,0),'nontrivial center')
    print('SU(2) to SO(3) lift tests',16*6*len(V),'faces after arbitrary link exchanges')

def time():
    cases=0
    for r in (Q(0),Q(1,7),Q(2,3),Q(1)):
        C=lambda n:3+r**n
        D=lambda n:C(n)-2*C(n+1)+C(n+2)
        for L in range(1,15):
            for n in range(6):
                big=C(n)-2*C(n+L)+C(n+2*L)
                need(big==sum(D(n+i+j) for i,j in product(range(L),repeat=2)),
                      'second difference dilation')
                need(big>=D(n)>=0,'retained diagonal')
                cases+=1
    # Gapless positive measure with density E exp(-E). Any finite
    # collection of vertical tests can see a strictly smaller ratio.
    C=lambda n:Q(1,(1+n)**2)
    D=lambda n:C(n)-2*C(n+1)+C(n+2)
    ratios=[D(n+1)/D(n) for n in (0,20,1000,100000)]
    need(all(0<v<1 for v in ratios) and ratios[-1]>Q(9999,10000),'no first rate')
    print('Exact dilations',cases,'gapless ratios',[round(float(x),7) for x in ratios])

if __name__=='__main__':
    commuting()
    interior()
    labels()
    filling()
    quaternion()
    time()
