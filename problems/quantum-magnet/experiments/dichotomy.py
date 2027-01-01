"""Finite checks for the thermal Pauli dichotomy and product-channel lemma.

Run with ./run experiments/dichotomy.py.
No input files are changed. Exact integer arithmetic tests the cubic relation,
the thermal covariance and the sign group. The entropy check uses NumPy.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
import math
import numpy as np


# Pair (a,b) in binary, represented by the integer a+2b, means a+b*alpha.
def mul(x,y):
    a,b=x&1,x>>1
    c,d=y&1,y>>1
    return (a*c ^ b*d)+2*(a*d ^ b*c ^ b*d)


def times(p,q,L=None):
    result=defaultdict(int)
    for a,va in p.items():
        for b,vb in q.items():
            k=tuple(x+y for x,y in zip(a,b))
            if L is not None:k=tuple(x%L for x in k)
            result[k]^=mul(va,vb)
    return {k:v for k,v in result.items() if v}


def power(a,n,L):
    r={(0,0,0):1}
    while n:
        if n&1:
            r=times(r,a,L)
        a=square(a,L)
        n>>=1
    return r


def square(a,L):
    r=defaultdict(int)
    for key,v in a.items():
        k=tuple(2*x%L for x in key)
        r[k]^=mul(v,v)
    return {k:v for k,v in r.items() if v}


zero=(0,0,0)
x,y,z=(1,0,0),(0,1,0),(0,0,1)
F={zero:1,x:1,y:1,z:1}
G={zero:1,(1,1,0):1,(1,0,1):1,(0,1,1):1}
P={zero:1,x:2,y:3}
Q={z:1,x:3,y:2}
H=times(P,Q)


def parity_recurrence():
    # Derive the parity classes using polynomial multiplication, including
    # square roots in GF(4). Each polynomial is recorded up to nonzero scale.
    rows={'1':{zero:1},'x+y':{x:1,y:1},'x':{x:1},'y':{y:1},
          'x+a*y':{x:1,y:2},'x+b*y':{x:1,y:3}}
    def normalize(m):
        v=m[min(m)]
        inv=mul(v,v)
        return tuple(sorted((k,mul(w,inv)) for k,w in m.items()))
    names={normalize(pol):name for name,pol in rows.items()}
    for name,pol in rows.items():
        terms=defaultdict(dict)
        for point,coefficient in times(H,pol).items():
            odd=tuple(x%2 for x in point)
            terms[odd][tuple(x//2 for x in point)]=mul(coefficient,coefficient)
        r=Counter(names[normalize(m)] for m in terms.values())
        if name=='1':assert r=={'1':6,'x+y':1}
        elif name=='x+y':assert r=={'1':4,'x':1,'y':1,'x+a*y':1,'x+b*y':1}
        else:assert r=={'1':3,'x+y':1,name:3}
    print('All six parity recurrences passed.')


def relation_weights():
    a,b=1,0
    loops={}
    for k in range(6):
        L=1<<k
        v=power(H,L-1,L)
        assert len(v)==a
        assert not times(v,F,L) and not times(v,G,L)
        for index in (0,1):
            t={key:1 for key,w in v.items() if w>>index&1}
            assert not times(t,F,L) and not times(t,G,L)
        loops[L]=v
        print('side',L,'GF(4) weight',len(v))
        a,b=6*a+b,8*a
    return loops


def kernel_L(L):
    # Eliminate the two-species X checks in ordinary binary coordinates.
    pivot={}
    relations=[]
    for n,coord in enumerate(product(range(L),repeat=3)):
        word=0
        for species,check in enumerate((F,G)):
            for delta in check:
                i,j,k=((c+d)%L for c,d in zip(coord,delta))
                word^=1<<(species*L**3+(i*L+j)*L+k)
        source=1<<n
        while word:
            key=word.bit_length()-1
            if key not in pivot:
                pivot[key]=(word,source)
                break
            old,tag=pivot[key]
            word^=old
            source^=tag
        if not word:relations.append(source)
    return relations


def covariance(v):
    # Center one occupied binary component and clip to a seven-cube.
    # The torus has side eight, so all physical masks are exact.
    L=8
    anchor=(0,0,7)
    assert v[anchor]&1
    positions={tuple((c-a+4)%8-4 for c,a in zip(key,anchor)):1
               for key,w in v.items() if w&1}
    clipped={key:1 for key in positions if max(map(abs,key))<=3}
    assert zero in clipped
    shell=set(times(clipped,F))|set(times(clipped,G))
    center=set(F)|set(G)
    sep=min(max(min((a-b)%L,(b-a)%L) for a,b in zip(i,j))
            for i in center for j in shell)
    assert sep==3 and len(clipped)==137
    label=sum(1<<(((i%8)*8+j%8)*8+k%8) for i,j,k in clipped)
    relations=kernel_L(L)
    assert len(relations)==15
    span=[0]
    for r in relations:span.extend(a^r for a in span[:])
    # Thermal check mean tanh J = 15/16. Common denominators cancel.
    weights=[15**i*16**(L**3-i) for i in range(L**3+1)]
    def moment(h):
        return sum(weights[(h^r).bit_count()] for r in span)
    norm=moment(0)
    v=Fraction(moment(1^label),norm)-Fraction(moment(1)*moment(label),norm**2)
    assert v>0 and abs(float(v)-.00024061388023372752)<1e-16
    print('8-cube X rank defect',len(relations),'clipped weight',len(clipped),
          'support separation',sep,'covariance',float(v))
    return v


def sign_test():
    # One periodic row of eight spins with nearest and next-nearest checks.
    # Compare the relevant conditional moments with the active lower bounds.
    N=8
    masks=[(1<<j)|(1<<((j+k)%N)) for k in (1,2) for j in range(N)]
    def checks(w):return sum(((w&m).bit_count()&1)<<i for i,m in enumerate(masks))
    vals=sorted(set(checks(w) for w in range(1<<N)))
    assert len(vals)==128
    # Couplings are J=log(2)/2 so weights z_i=+1 carry twice the mass.
    weight={v:2**(len(masks)-v.bit_count()) for v in vals}
    norm=sum(weight.values())
    def char(x,h):return (-1)**((x&h).bit_count())
    tests=0
    for clip in [0b111,0b11111,0b1111111]:
        direct=Fraction(sum(char(x,clip^1)*weight[x] for x in vals),norm)
        direct-=Fraction(sum(char(x,1)*weight[x] for x in vals)*
                         sum(char(x,clip)*weight[x] for x in vals),norm**2)
        summed=0
        for z in vals:
            if not (char(z,clip)==char(z,1)==-1):continue
            v=sum(char(x,clip^1)*weight[x]*weight[x^z] for x in vals)
            assert v>=0
            if (clip^1)&z==0:
                mass=sum(weight[x]*weight[x^z] for x in vals)
                assert Fraction(v,mass)>=Fraction(3,5)**(clip.bit_count()-1)
            summed+=v
            tests+=1
        assert direct==Fraction(2*summed,norm**2)>0
    print('Redundant check group, conditional signs',tests)


def odd_prime_test():
    ratios=[]
    errors=[]
    for dimension in [3,5,7]:
        p=dimension
        words=np.array(list(product(range(p),repeat=3)))
        checks=np.array([[1,0,0],[0,1,0],[0,0,1],[1,2,1],[1,1,2],[2,1,1]],dtype=int)
        values=(words@checks.T)%p
        angles=2*np.pi*values/p
        c=np.cos(angles)
        couplings=np.array([.33,.51,.23,.19,.38,.44])
        raw=np.exp(c@couplings)
        law=raw/raw.sum()
        for is_circuit in [False,True]:
            if is_circuit:
                B=[0,1,2,3]
                selected=np.array([1,0,0,1])
                u,v=angles[:,0],angles[:,3]
            else:
                B=[0,1,2]
                selected=np.array([1,0,0])
                u,v=angles[:,0],angles[:,0]+angles[:,1]-angles[:,2]
            other=[i for i in range(6) if i not in B]
            cov=law@(np.cos(u)*np.cos(v))-(law@np.cos(u))*(law@np.cos(v))
            kernel=np.exp((2*couplings*c)@c.T)
            s=np.sin(u)*np.sin(v)
            paired=2*s@kernel@s/raw.sum()**2
            errors.append(abs(cov-paired))
            assert cov>1e-12
            target=(np.min(np.stack([values[:,B],p-values[:,B]]),axis=0)==selected).all(axis=1)
            tsel=target.astype(float)
            assert np.sum(target)==2 and np.ptp(s[target])<1e-13
            # The exact weight restricted to this event and the reduced kernel
            # furnish a finite lower bound using the polynomial coefficient norm.
            alphabet=np.cos(2*np.pi*np.arange((p+1)//2)/p)
            poly=np.linalg.inv(np.vander(alphabet,increasing=True))
            weight=1.
            for j,x in zip(B,selected):
                weight*=sum(z*z*math.factorial(k)/(2*couplings[j])**k
                            for k,z in enumerate(poly[:,x]))
            reduced=np.exp((2*couplings[other]*c[:,other])@c[:,other].T)
            lower=2*s[target][0]**2*(tsel@reduced@tsel)/(weight*raw.sum()**2)
            assert 0<lower<=cov
            ratios.append(lower/cov)
    assert max(errors)<1e-12
    print('Odd primes, six pairs, maximum residual',max(errors),
          'minimum and maximum bound ratios',min(ratios),max(ratios))


def entropy_test():
    rng=np.random.default_rng(944723)
    dag=lambda x:x.conj().T
    def haar(n):
        return np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]
    def power(a,r):
        t,V=np.linalg.eigh(a)
        return (V*t**r)@dag(V)
    def entropy(a):
        vals=np.linalg.eigvalsh(a)
        vals=vals[vals>1e-15]
        return -np.dot(vals,np.log(vals))
    def density(n):
        x=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
        rho=dag(x)@x+.1*np.eye(n)
        return rho/np.trace(rho).real
    def output(U,rho):
        y=U@rho@dag(U)
        # Input order (S1,E1,S2,E2,R) and output order (E,S,R).
        return np.einsum('abac->bc',y.reshape(4,8,4,8))
    residual=0
    strongest=0
    for _ in range(12):
        # General Haar rotation on two enlarged cells. Each forward cone
        # reaches both physical sites. A pure output on SE supplies tau.
        U=haar(16)
        vec=U[:,0].reshape(4,4)
        tau=vec.T@vec.conj()
        R0=density(8)
        eta=np.einsum('abad->bd',R0.reshape(4,2,4,2))
        sigma=np.kron(tau,eta)
        full=np.kron(U,np.eye(2))
        w=rng.normal()
        X=power(R0,.5+1j*w)@power(sigma,-.5-1j*w)
        Y=dag(full)@np.kron(np.eye(4),X)@full
        lam=Y[:,:2]@eta@dag(Y[:,:2])
        rec=output(full,lam)
        residual=max(residual,np.linalg.norm(rec-R0))
        D=entropy(eta)-entropy(R0)
        vals,M=np.linalg.eigh(tau)
        D-=np.trace(R0@np.kron((M*np.log(vals))@dag(M),np.eye(2))).real
        c=math.log(4/vals.min())
        disc=np.zeros_like(lam)
        Q=np.zeros_like(lam)
        p=[]
        b=0.
        for s in range(4):
            mask=np.diag([int(((a!=0)+2*(b!=0))==s)
                          for a,b,r in product(range(4),range(4),range(2))])
            q=mask@lam@mask
            disc+=q
            Q+=q*math.exp(-c*s.bit_count())
            a=np.trace(q).real
            p.append(a)
            b+=a*s.bit_count()
        assert np.linalg.eigvalsh(sigma-output(full,Q)).min()>-1e-11
        right=b*c+entropy(disc)-entropy(lam)
        H=-np.dot(p,np.log(p))
        assert D<=right+1e-10 and right<=b*c+H+1e-10
        strongest=max(strongest,D/right)
    print('Twelve discarded-output entropy checks, largest residual',residual,
          'largest ratio',strongest)
    assert residual<1e-10


if __name__=='__main__':
    parity_recurrence()
    loops=relation_weights()
    covariance(loops[8])
    sign_test()
    odd_prime_test()
    entropy_test()
