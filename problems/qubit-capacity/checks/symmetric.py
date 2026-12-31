#!/usr/bin/env python3
"""Rational certificates for broadcasting the two and three spin restrictions.

No optimization or external library. Coordinates in Sym^a are the sums of
weight-i words, with squared norm binom(a,i). The highest vectors listed here
define positive twirled states. The common marginal of the swap-averaged extension is compared on
every input matrix unit.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, prod

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

# Keys ijk are numbers of down spins in the three registers.
def vector(**kw):
    return {tuple(map(int,k[1:])):F(v) for k,v in kw.items()}

SYMMETRIC = (
    vector(x120=1,x003='-9/2',x012='1/2',x021='1/2',x030='-9/2',x102=1,x111='-2/3'),
    vector(x300=1,x003='1/4',x012='-1/12',x021='-1/12',x030='1/4',
           x111='1/9',x201='-1/6',x210='-1/6'),
)
ALTERNATING = (
    vector(x030=1,x003=-1,x012='1/3',x021='-1/3'),
    vector(x210=1,x012=-1,x021=1,x102=1,x120=-1,x201=-1),
)
MIXED = (
    vector(x210=1,x021=-3,x030=9,x111=2,x120=-2,x201=-3),
    vector(x300=1,x021=-1,x030=2,x111='2/3',x120='-1/3',x201=-1),
)
TRIPLE = (
    ((3,3,3),3,SYMMETRIC,1,12),
    ((3,3,3),3,SYMMETRIC,3,37),
    ((3,3,3),3,ALTERNATING,5,22),
    ((3,3,1),1,MIXED,3,-11),
    ((3,3,1),1,MIXED,11,-40),
)
PAIR = (
    vector(x020=1,x002=1,x011='-1/2'),
    vector(x200=1,x011='1/4',x101='-1/4',x110='-1/4'),
)
ROUTE = vector(x200=1,x020=1,x110='-1/2')

def combine(u,v,x,y):
    return {i:a for i in (u.keys() | v.keys()) if (a:=x*u.get(i,0)+y*v.get(i,0))}

def act(dim,v,direction):
    out=defaultdict(F)
    for w,a in v.items():
        for j,x in enumerate(w):
            if 0 <= x+direction <= dim[j]:
                y=list(w)
                y[j]+=direction
                out[tuple(y)] += a*(x+1 if direction == 1 else dim[j]-x+1)
    return {w:a for w,a in out.items() if a}

def norm(dim,v):
    return sum(a*a*prod(comb(d,i) for d,i in zip(dim,w)) for w,a in v.items())

def multiplet(dim,k,v):
    require(all(sum(dim)-2*sum(w)==k for w in v),'weight')
    require(not act(dim,v,-1),'highest weight')
    lead = norm(dim,v)
    require(lead>0,'zero vector')
    y=v
    for i in range(k+1):
        require(norm(dim,y)==lead*comb(k,i),'multiplet normalization')
        yield y
        y={w:a/(i+1) for w,a in act(dim,y,1).items()}
    require(not y,'lowest weight')

def marginal(dim,k,u,v):
    """Output probabilities conditional on the highest physical input.

    The reference in the spin-flipped Choi state is at its lowest weight.
    Average over the receiver swap and normalize outside this function.
    """
    n,b,c=dim
    f=defaultdict(F)
    for i,(x,y) in enumerate(zip(multiplet(dim,k,u),multiplet(dim,k,v))):
        for (a,j,l),val in x.items():
            if a==n:
                h=F((n+1)*comb(b,j)*comb(c,l),2*(k+1)*comb(k,i))*val*y.get((a,j,l),0)
                f[b,j]+=h
                f[c,l]+=h
    return [f[z] for z in basis(n)]

def basis(n):
    return [(b,j) for b in range(n,-1,-2) for j in range(b+1)]

def target(n,t):
    p,r=(1+t)/2,(1-t)/2
    return [(comb(n,(n-b)//2)-(comb(n,(n-b)//2-1) if n>b else 0))
            *p**((n+b)//2-j)*r**((n-b)//2+j) for b,j in basis(n)]

def entry_col(dim,k,u,v,x,y):
    a=combine(u,v,x,y)
    strip=marginal(dim,k,a,a)
    z=norm(dim,a)
    require(sum(strip)==z,'column trace')
    return [q/z for q in strip]

def solve(cols,rhs):
    n=len(rhs)
    rows=[list(r)+[b] for r,b in zip(zip(*cols),rhs)]
    require(len(cols)==len(rows)==n,'square')
    for j in range(n):
        i=next(i for i in range(j,n) if rows[i][j])
        rows[j],rows[i]=rows[i],rows[j]
        rows[j]=[v/rows[j][j] for v in rows[j]]
        for i in range(n):
            if i!=j:
                rows[i]=[v-rows[i][j]*w for v,w in zip(rows[i],rows[j])]
    sol=[r[-1] for r in rows]
    require([sum(a*b for a,b in zip(r,sol)) for r in zip(*cols)]==rhs,'linear system')
    return sol

def pair(t):
    u,v=PAIR
    d=(2,2,2)
    cols=[marginal(d,2,u,u), [2*x for x in marginal(d,2,u,v)],
          marginal(d,2,v,v), marginal((2,2,0),0,ROUTE,ROUTE)]
    a,b,c,y=solve(cols,target(2,t))
    p,r=(1+t)/2,(1-t)/2
    v0=F(4,5)*(p*p-r*r-p*r)
    require((a,b,c,y)==(r*r,r*r+v0/2-p*r,v0,F(2,3)*p*r),
            'pair coefficient formula')
    return a,b,c,y

def poly(t):
    return 31*t**4-22*t**3+29*t**2-28*t+6

def triple():
    cols=[entry_col(dim,k,*uv,x,y) for dim,k,uv,x,y in TRIPLE]+[[F(1,6)]*6]
    t=F(17,25)
    sol=solve(cols,target(3,t))
    require(min(sol)>0 and sum(sol)==1,'positive mixture')
    return sol

def expand(n,b,j):
    """Expand a Dicke vector. For b=n-2 attach an unnormalized singlet.

    Average over the position of its two slots and divide outer products
    by the squared norm of the singlet.
    """
    if n == b:
        return [({x:1 for x in range(1<<n) if x.bit_count()==j},F(1))]
    require(n==b+2,'unexpected spin')
    result=[]
    for i in range(n):
        for k in range(i):
            data={}
            for x in range(1<<n):
                a,bx=(x>>i)&1,(x>>k)&1
                if a+bx==1 and x.bit_count()==j+1:
                    data[x]=a-bx
            result.append((data,F(1,2*comb(n,2))))
    return result

def emit(out, n, mode, left, right, weight):
    """Extend a spin block to n output qubits. Choi row keys are (A,B,A',B')."""
    a,b=left
    d,e=right
    for (y,w),(z,_) in zip(expand(n,mode,b),expand(n,mode,e)):
        for i,x in y.items():
            for j,r in z.items():
                out[a,i,d,j]+=weight*w*x*r

def orbit(out,dim,k,u,v,weight):
    n=dim[0]
    xs=list(multiplet(dim,k,u))
    ys=list(multiplet(dim,k,v))
    for i,(x,y) in enumerate(zip(xs,ys)):
        unit=weight/(2*(k+1)*comb(k,i))
        for S,T in ((1,2),(2,1)):
            for w,l in x.items():
                for z,r in y.items():
                    if w[T]==z[T]:
                        emit(out,n,dim[S],(w[0],w[S]),(z[0],z[S]),
                             unit*l*r*comb(dim[T],w[T]))

def broadcast(n,t):
    out=defaultdict(F)
    if n==2:
        a,b,c,y=pair(t)
        require(a>0 and c>0 and a*c>=b*b and y>=0,'pair matrix not positive')
        for i,j in product(range(2), repeat=2):
            orbit(out,(2,2,2),2,PAIR[i],PAIR[j],((a,b),(b,c))[i][j])
        orbit(out,(2,2,0),0,ROUTE,ROUTE,y)
    elif n==3:
        require(t==F(17,25),'triple endpoint')
        weights=triple()
        for (dim,k,uv,x,y),w in zip(TRIPLE,weights):
            v=combine(*uv,x,y)
            orbit(out,dim,k,v,v,w/norm(dim,v))
        # Uniform over spin and magnetic labels is a replacement channel.
        for a,(b,j) in product(range(4),basis(3)):
            emit(out,3,b,(a,j),(a,j),weights[-1]/(24*comb(3,a)*comb(b,j)))
    return {u:v for u,v in out.items() if v}

def physical(n,t):
    """From the spin-flipped maximally entangled state to the physical output."""
    p,r=(1+t)/2,(1-t)/2
    out=defaultdict(F)
    for a,b in product(range(n+1),repeat=2):
        h=F((-1)**(a+b),(n+1)*comb(n,a)*comb(n,b))
        for x,y in product(range(1<<n),repeat=2):
            if x.bit_count()!=n-a or y.bit_count()!=n-b:continue
            different=(x^y).bit_count()
            for z in range(1<<n):
                if (x^y)&z:continue
                f=z.bit_count()
                out[a,x^z,b,y^z]+=h*t**different*r**f*p**(n-different-f)
    return {u:v for u,v in out.items() if v}

def reject(reason, action):
    try:
        action()
    except ValueError:
        return
    raise ValueError('negative control failed: '+reason)

def main():
    for n,t in [(2,F(2,3)),(2,F(10127,15000)),(2,F(6759,10000)),(3,F(17,25))]:
        matrix=broadcast(n,t)
        direct=physical(n,t)
        require(matrix==direct, f'Choi mismatch at {n} {t}')
        require(sum(v*comb(n,a) for (a,b,x,y),v in matrix.items()
                    if (a,b)==(x,y))==1,'Choi trace')
        require(matrix!=physical(n,t+F(1,10**8)), 'wrong-noise control')
        print(f'{n} sites, t={t}: all {(n+1)**2} matrix units agree')
    require(poly(F(6759,10000))<0<poly(F(676,1000)),'root bracket')
    for x in (F(0),F(1,3),F(2,3),F(10127,15000),F(1)):
        a,b,c,_=pair(x)
        require(a*c-b*b==-poly(x)/100,'pair determinant identity')
    reject('outside the pair range',lambda:broadcast(2,F(676,1000)))
    bad=dict(MIXED[0])
    bad[1,2,0]-=1
    reject('wrong highest vector',lambda:list(multiplet((3,3,1),1,bad)))
    print('Triple mixture',*[str(x) for x in triple()])
    print('Pair polynomial and negative controls passed.')

if __name__=='__main__':
    main()
