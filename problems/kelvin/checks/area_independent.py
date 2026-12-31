#!/usr/bin/env python3
"""Independent arithmetic audit of the degree-six witness.

Use unweighted Voronoi incidences, symbolic control identifications, Cartesian
power polynomials, and independently validated rational cubature on the square.
There is no dependency on the primary verifier, its transcripts or a solver.
"""
from fractions import Fraction as R
from itertools import product, combinations, permutations
from functools import cache
from math import comb, factorial as fac, isqrt, lcm
from pathlib import Path
import json

sites=((0,0,0),(2,2,2),(1,0,2),(3,0,2),(2,1,0),(2,3,0),(0,2,1),(0,2,3))
zero=sites[0]
axes=(0,1,2)
shift=R(44623005816611860911059810807,18705036081138896855189025558000000000000)
root=Path(__file__).resolve().parents[1]
def add(a,b):return tuple(x+y for x,y in zip(a,b,strict=True))
def sub(a,b):return tuple(x-y for x,y in zip(a,b,strict=True))
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def mul(k,a):return tuple(k*x for x in a)
def cross(a,b):return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in axes)
def norm(x):return dot(x,x)
def site(x):return tuple(a%4 for a in x)

def skeleton():
    """Reconstruct by cutting doubled coordinates with *unweighted* bisectors."""
    out=set()
    for x in sites:
        # The resulting polyhedron has radius < 3/2. A site at distance
        # at least 3 cannot affect it. A positive spanning set gives boundedness.
        D=[d for d in product(range(-2,3),repeat=3) if 0<norm(d)<9 and site(add(x,d)) in sites]
        assert tuple(map(sum,zip(*D)))==zero
        V={}
        for a,b,c in combinations(D,3):
            det=dot(a,cross(b,c))
            if not det:continue
            v=add(add(mul(norm(a),cross(b,c)),mul(norm(b),cross(c,a))),mul(norm(c),cross(a,b)))
            if det<0:v,det=mul(-1,v),-det
            if any(dot(v,d)>det*norm(d) for d in D):continue
            s=frozenset([zero]+[d for d in D if dot(v,d)==det*norm(d)])
            assert len(s)==4 and norm(v)<9*det*det
            V[s]=mul(R(1,2*det),v)
        assert len(V)==(20 if x in sites[:2] else 24)
        for n in D:
            face=[a for a in V if n in a]
            if not face:continue
            center=tuple(sum(t)/len(face) for t in zip(*(V[v] for v in face)))
            count=0
            for a,b in combinations(face,2):
                if len(a&b)!=3:continue
                t=dot(n,cross(sub(V[a],center),sub(V[b],center)))
                assert t
                out.add((x,n,a,b) if t>0 else (x,n,b,a))
                count+=1
            assert 5<=count==len(face)<=6
    assert len(out)==552
    return out

def triangle(p):
    return [(i,j) for i in range(p+1) for j in range(p+1-i)]

def assemble(data):
    assert (data['degree'],data['subdivisions'],data['scale'])==(6,4,10**12)
    assert len(data['fans'])==8
    q=data['scale']
    full=lcm(q,shift.denominator)
    todo=skeleton()
    controls={}
    weights=[]
    for (x,n,a,b),P in data['fans']:
        assert len(P)==325 and all(len(v)==3 and all(type(t) is int for t in v) for v in P)
        orbit=set()
        # (1,1) is strictly internal to the first small triangle.
        C={ij:add(mul(full//q,v),mul(int(shift*full) if ij==(1,1) and tuple(x) in sites[:2] else 0,n))
           for ij,v in zip(triangle(24),P,strict=True)}
        for perm in permutations(axes):
            odd=(perm[1]-perm[0])%3!=1
            for s in product((-1,1),repeat=3):
                def rot(v):return tuple(s[i]*v[perm[i]] for i in axes)
                def at(t):return frozenset(map(rot,t))
                y=site(add(rot(x),(2*odd,)*3))
                d=rot(n)
                e,f=at(a),at(b)
                flipped=(s[0]*s[1]*s[2]<0)!=odd
                r,t=(f,e) if flipped else (e,f)
                orbit.add((y,d,r,t))
                def other(g):return frozenset(sub(v,d) for v in g)
                orbit.add((site(add(y,d)),mul(-1,d),other(t),other(r)))
                # A knot is the formal sum of its nonzero incidence labels,
                # modulo simultaneous period shifts on all participating sites.
                def label(g):return [add(y,v) for v in g]
                labels=[label([zero,d]),label(e),label(f)]
                for (i,j),v in C.items():
                    support=[(k,w) for k,w in zip((24-i-j,i,j),labels) if k]
                    u=min(z for k,w in support for z in w)
                    base=sub(u,site(u))
                    key=tuple(sorted((k,tuple(sorted(sub(z,base) for z in w))) for k,w in support))
                    value=add(mul(full//2,sub(y,base)),rot(v))
                    assert controls.setdefault(key,value)==value, 'nonmatching trace'
        assert orbit<=todo and len(orbit)%2==0
        todo-=orbit
        weights.append((tuple(x),n,len(orbit)//2,P))
    assert not todo and len(controls)==78392 and sum(w[2] for w in weights)==276
    print('oriented fans 552   symbolic controls',len(controls),'  fan weights',*[w[2] for w in weights],flush=True)
    return weights

# Polynomial keys are 128*i+j for u^i v^j. Maximum degree here is 72.
def key(i,j):return i*128+j
def combine(*pairs):
    out={}
    for weight,p in pairs:
        for k,x in p.items():out[k]=out.get(k,0)+weight*x
    return {k:x for k,x in out.items() if x}
def prod(a,b):
    if len(a)>len(b):a,b=b,a
    c={}
    for i,x in a.items():
        for j,y in b.items():c[i+j]=c.get(i+j,0)+x*y
    return c
@cache
def differences(d,i,j):
    return [(a,b,(-1)**(i+j-a-b)*comb(i,a)*comb(j,b))
            for a in range(i+1) for b in range(j+1)]
def poly(P):
    return {key(i,j):comb(6,i)*comb(6-i,j)*sum(t*P[a,b] for a,b,t in differences(6,i,j))
            for i,j in triangle(6)}
def jacobian(X):
    U=[{k-128:(k//128)*t for k,t in a.items() if k>=128} for a in X]
    V=[{k-1:(k%128)*t for k,t in a.items() if k%128} for a in X]
    return [combine((1,prod(U[i-2],V[i-1])),(-1,prod(U[i-1],V[i-2]))) for i in axes]
@cache
def moment(d):
    # All integrals have the common denominator (d+2)!.
    return {key(i,j):fac(i)*fac(j)*(fac(d+2)//fac(i+j+2)) for i,j in triangle(d)}
def integral(a,d):
    T=moment(d)
    return R(sum(t*T[k] for k,t in a.items()),fac(d+2))
def integral_pair(a,b,d):
    T=moment(d)
    return R(sum(x*sum(y*T[i+j] for j,y in b.items()) for i,x in a.items()),fac(d+2))
@cache
def bern(i,j):
    # Power coefficients to degree 16 Bernstein values, numerator over 16!
    return [(key(a,b),comb(i,a)*comb(j,b)*fac(a)*fac(b)*fac(16-a-b))
            for a in range(i+1) for b in range(j+1)]
def volume(P,Q):
    m=min(sum(P.get(k,0)*w for k,w in bern(i,j)) for i,j in triangle(16))
    assert m>0, 'failed cone orientation'
    return integral(P,16)/(3*Q**3),R(m,fac(16)*Q**3)

@cache
def grid(i,j,d):
    return {key(a,b):i**a*j**b*d**(20-a-b) for a,b in triangle(20)}
@cache
def basis(i,j,d):
    # Newton interpolation in the binomial basis on the integer simplex.
    P={0:fac(d)//(fac(i)*fac(j))}
    for h in range(i):P=prod(P,{128:d,0:-h})
    for h in range(j):P=prod(P,{1:d,0:-h})
    return P
def reciprocal(J,Q,d=8):
    # g = |J/Q^2|^2. Build a reciprocal length polynomial b for z=b*sqrt(g).
    G=combine(*[(1,prod(t,t)) for t in J])
    D=Q**4
    scale=10**30
    v={}
    for i,j in triangle(d):
        E=grid(i,j,d)
        v[i,j]=isqrt((scale**2*D*d**20)//sum(E[k]*x for k,x in G.items()))
    B=combine(*[(sum(t*v[a,b] for a,b,t in differences(d,i,j)),basis(i,j,d)) for i,j in triangle(d)])
    C=scale*fac(d)
    assert d<=16 and all(sum(B.get(k,0)*w for k,w in bern(i,j))>0 for i,j in triangle(16))
    # f=g*b, h=1-g*b*b. Then 0 <= sqrt(g)-f*(1+h/2) <= sqrt(g)*h^2.
    F=prod(G,B)
    H=combine((1,{0:C*C*D}),(-1,prod(F,B)))
    lower=(integral(F,20+d)+integral_pair(F,H,40+3*d)/(2*C*C*D))/(C*D)
    mx=R(1+isqrt(sum(map(abs,G.values()))),Q**2)
    error=mx*integral_pair(H,H,40+4*d)/(C*C*D)**2
    assert lower>0 and error>=0
    return lower,lower+error

def pieces():
    for i,j in triangle(3):
        yield [(6*i+a,6*j+b) for a,b in triangle(6)]
        if i+j<3:yield [(6*(i+1)-a,6*(j+1)-b) for a,b in triangle(6)]

def main():
    if not __debug__:raise SystemExit('Assertions required')
    data=json.loads((root/'results/fans64.json').read_text())
    q=data['scale']
    from box_quadrature import area,stats
    weights=assemble(data)
    v=[0,0]
    safeguard=1
    lo=hi=count=0
    for no,(x,n,m,P) in enumerate(weights,1):
        Y=dict(zip(triangle(24),P,strict=True))
        k=int(x not in sites[:2])
        l=int(site(add(x,n)) not in sites[:2])
        assert l==1
        for T in pieces():
            Q=lcm(q,shift.denominator) if k==0 and (1,1) in T else q
            X=[poly({ij:Y[u][i]*(Q//q)+(int(shift*Q)*n[i] if u==(1,1) and not k else 0)
                     for ij,u in zip(triangle(6),T,strict=True)}) for i in axes]
            J=jacobian(X)
            a=combine(*[(1,prod(f,g)) for f,g in zip(X,J)])
            b=combine((-1,a),*[(n[i]*Q//2,J[i]) for i in axes])
            for side,p in [(k,a),(l,b)]:
                w,margin=volume(p,Q)
                v[side]+=m*w
                safeguard=min(safeguard,margin)
            L,H=area(J,Q)
            lo+=m*L
            hi+=m*H
            count+=m
        print('orbit',no,'  through patch',count,flush=True)
    print('orders and rectangle counts',sorted(stats.items()))
    assert count==4416 and v==[2,6]
    print('physical patches',count,'  total volumes',*v,'  cone coefficients above',int(safeguard*10**12)-1,'/ 10^12')
    lo/=4
    hi/=4
    unit=10**24
    print('mean full area x 10^24 between',int(lo*unit),'and',-(-hi*unit//1))
    print('lower endpoint above 5.28833',lo>R(528833,100000))
    assert hi-lo<R(1,10**21) and lo>R(528833,100000)
if __name__=='__main__':main()
