"""Checks for components.tex. Python 3.11+, standard library only.

A finite subgroup of SU(3) with clock and shift generators models lifts
of PSU(3) in the presence of a component group S3 acting through parity.
Only the covering calculation is tested in this example. The scalar
integrals and the order of the heat shift are checked separately.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import permutations,product,combinations
from functools import cache
from math import exp,factorial
from pathlib import Path
from random import Random
import hashlib


def need(v,why):
    if not v:raise ArithmeticError(why)

S=tuple(permutations(range(3)))
unit=S[0]
one=(0,0,0,unit)

@cache
def parity(s):
    return (-1)**sum(s[i]>s[j] for i,j in combinations(range(3),2))

@cache
def comp(s,t):
    return tuple(s[i] for i in t)

def z(c):
    return (0,0,c%3,unit)

def mul(u,v):
    # Y^b X^a z^c, XY=zYX. Odd permutations conjugate entries.
    a,b,c,s=u
    x,y,d,t=v
    return ((a+parity(s)*x)%3,(b+y)%3,
            (c+parity(s)*d+a*y)%3,comp(s,t))

def inv(u):
    a,b,c,s=u
    return ((-parity(s)*a)%3,(-b)%3,((a*b-c)*parity(s))%3,
            tuple(s.index(i) for i in range(3)))

def chain(*items):
    t=one
    for v in items:t=mul(t,v)
    return t

def shift(x,i,n,h=1):
    return x[:i]+((x[i]+h)%n,)+x[i+1:]

def faces(U,x,i,j,n,h=1):
    return chain(U[x,i],U[shift(x,i,n,h),j],inv(U[shift(x,j,n,h),i]),inv(U[x,j]))

def gauge():
    rng=Random(971018)
    def random(signs=S):
        return (*(rng.randrange(3) for _ in range(3)),rng.choice(signs))
    for t in product(range(3),range(3),range(3),S):
        need(mul(t,inv(t))==mul(inv(t),t)==one,'inverse')
        need(chain(t,z(1),inv(t))==z(parity(t[3])),'component action')
    need(comp(S[1],S[2])!=comp(S[2],S[1]),'components do not commute')
    n,L=6,3
    axes=tuple(range(4))
    pts=tuple(product(range(n),repeat=4))
    edges=tuple(product(pts,axes))
    roots=tuple(product(range(0,n,L),repeat=4))
    squares=tuple(product(pts,combinations(axes,2)))
    U,G={}, {x:random() for x in pts}
    for x,i in edges:
        # A component holonomy remains on the 0-cycle.
        h=S[1] if i==0 and x[0]==n-1 else unit
        U[x,i]=chain(G[x],random((h,)),inv(G[shift(x,i,n)]))
    P=chain(*(U[(i,0,0,0),0] for i in range(n)))
    need(parity(P[3])==-1,'nontrivial holonomy')
    T={(x,i,j):faces(U,x,i,j,n) for x,(i,j) in squares}
    need(all(u[3]==unit for u in T.values()),'component flatness')
    def subdivision(V,chosen):
        D={}
        for x,(i,j) in squares:
            t=mul(faces(V,x,i,j,n),inv(chosen[x,i,j]))
            need(t==z(t[2]),'cover projection')
            D[x,i,j]=t[2]
        # Twisted closure, evaluated in the frame at x.
        misses=0
        for x,(i,j,k) in product(pts,combinations(axes,3)):
            def dd(i,j,k,twist):
                sign=parity(V[x,i][3]) if twist else 1
                return sign*D[shift(x,i,n),j,k]-D[x,j,k]
            def total(tw):return (dd(i,j,k,tw)-dd(j,i,k,tw)+dd(k,i,j,tw))%3
            need(not total(True),'twisted cube identity')
            misses+=bool(total(False))
        def straight(x,i,l):
            return chain(*(V[shift(x,i,n,t),i] for t in range(l)))
        coarse={(x,i):straight(x,i,L) for x,i in product(roots,axes)}
        lifts={}
        for x,(i,j) in product(roots,combinations(axes,2)):
            s=0
            for pi,pj in product(range(L),repeat=2):
                y=shift(x,i,n,pi)
                u=shift(y,j,n,pj)
                carrier=mul(straight(x,i,pi),straight(y,j,pj))
                s+=parity(carrier[3])*D[u,i,j]
            lifts[x,i,j]=mul(faces(coarse,x,i,j,n,L),z(-s))
        return lifts,misses
    ref,count=subdivision(U,T)
    need(count==0,'initially zero discrepancy')
    W={e:mul(z(rng.randrange(3)),m) for e,m in U.items()}
    h,mistakes=subdivision(W,T)
    need(h==ref,'subdivision independent of link lifts')
    need(mistakes>100,'untwisted rule should fail')
    A={x:random() for x in pts}
    W1={(x,i):chain(A[x],m,inv(A[shift(x,i,n)])) for (x,i),m in W.items()}
    transform=lambda table:{(x,i,j):chain(A[x],v,inv(A[x])) for (x,i,j),v in table.items()}
    h1,count2=subdivision(W1,transform(T))
    need(h1==transform(h),'gauge covariance')
    # Change lifted links simultaneously and use the same face comparisons.
    W2={e:mul(random((unit,)),m) for e,m in W.items()}
    T2={(x,i,j):chain(faces(W2,x,i,j,n),inv(faces(W,x,i,j,n)),v)
        for (x,i,j),v in T.items()}
    _,count3=subdivision(W2,T2)
    need(count3==mistakes,'discrepancies preserved')
    print('PSU(3) with S3 components, twisted cube checks',4*len(pts)*4,
          'coarse faces',len(ref),'untwisted failures',mistakes)

def scalar():
    # Integral of (E^2-p^2)^2 over the 3-ball. Remove the pi factor.
    v=4*(Q(1,3)-2*Q(1,5)+Q(1,7))
    need(v*factorial(7)==1536,'joint scaling normalization')
    need(v/Q(512*8)==Q(3,factorial(8)),'cumulative coefficient')
    # Even Taylor coefficients in a real spatial tilt at theta=1.
    # Divide the integral by the zero-tilt value.
    for j in range(15):
        moment=Q(1,3+2*j)-2*Q(1,5+2*j)+Q(1,7+2*j)
        c=4*moment*factorial(7+2*j)/(1536*factorial(2*j+1))
        need(c==Q((j+3)*(j+2)*(j+1),6),'timelike boost')
    # A finite spectral vector and distinct positive heights. The test
    # transform is multiplied by exp(-u*omega), also in the left factor.
    basis=[(0,1.),(.0001,.4),(1.,.1),(5.,12.)]
    kernel=lambda t:sum(w*exp(-t*x) for x,w in basis)
    u,t=.21,.72
    left=sum((w**.5*exp(-u*x))*exp(-t*x)*(w**.5*exp(-u*x)) for x,w in basis)
    need(abs(left-kernel(t+2*u))<1e-12,'height sign')
    wrong=sum(w*exp(-t*x) for x,w in basis)
    need(abs(left-wrong)>.1,'wrong reflected sign')
    print('Boost expansion, 15 exact coefficients and heat sign checked')

def source(path):
    root=path/'november'
    known={s:h for h,s in (k.split(maxsplit=1) for k in
                        (root/'SOURCES.sha256').read_text().splitlines() if k.strip())}
    checks={
      'Geometry':['def IsSimple','ideal = ⊥ ∨ ideal = gauge.lieAlgebra'],
      'LatticeFields':['structure AdjointOn','starToken','physicalLabel','reflection (v'],
      'Wightman':['uniqueVacuum','normalizedVacuum','cyclicVacuum','positiveEnergy','pullback'],
      'VacuumReconstruction':['structure PhaseSource','commonAdjoint','sliceGrowth','integrable',
                              'boundary','tensor','structure Phases','continuedStress'],
      'CorrelationHierarchy':['orderedTube','represents','covers','characterContinuity','mixture',
                              'amplitudePositive','shortDistance : Tendsto'],
      'ShortDistance':['structure MaxwellLimit','phaseBound : PhaseBound T','fixedFields'],
      'FieldMeasurements':['def PhaseBound','T.correlation s a','T.correlation t a'],
      'FiniteVolume':['structure FixedPointReturns','fixedPeriod','nodePosition'],
      'Existence':['structure ContinuumLimit','vacuumSectors','pointwise','adjoints','ultraviolet'],
      'PerturbativeMatching':['structure MatchedRun','refinement (periods','continuum : Wilson.ContinuumLimit'],
      'WilsonProof/Construction':['theorem matchedRun','publishedRun','reference := electedReference',
                                  'refinementOnPublishedRun','physicalHierarchy']}
    for stem,terms in checks.items():
        name='lean/YangMills/'+stem+'.lean'
        b=(root/name).read_bytes()
        need(hashlib.sha256(b).hexdigest()==known[name],name)
        for marker in terms: need(marker in b.decode(),(name,marker))
    print('November source declarations and revision manifest checked for',len(checks),'files')

if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('--sources',type=Path)
    a=parser.parse_args()
    gauge()
    scalar()
    if a.sources:source(a.sources)
