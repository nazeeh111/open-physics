"""Rational verification of three-copy bounds. Python standard library only.

This expands physical Pauli coefficients directly. It does not call the
search program or use its numerical basis of the equality space.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product
import json
from math import comb, gcd, lcm
from pathlib import Path


def check(b, reason):
    if not b:
        raise ValueError(reason)


def label(w):
    # 0 empty, 1/2/3 matching copies 01/02/12, 4 three different axes.
    if w.count(4)%2:
        return None
    return tuple(sorted(w.count(j) for j in (1,2,3)))+(w.count(4),)


indices=sorted(set(t for w in combinations_with_replacement(range(5),7)
                   if (t:=label(w)) is not None))
unit=indices.index((0,0,0,0))


def tag(p,q):
    if p==q:
        return 1 if p else 0
    if not q:
        return 2
    if not p:
        return 3
    return 4


def phi(p,q):
    # i-exponent for the Hermitian Pauli product. 1,2,3 are X,Y,Z.
    return 0 if 0 in (p,q) or p==q else (1 if (q-p)%3==1 else 3)


def times(a,b):
    out=Counter()
    for l,x in a.items():
        for m,y in b.items():
            out[tuple(sorted(l+m))]+=x*y
    return {k:v for k,v in out.items() if v}


def fold(polynomial):
    row=[0]*len(indices)
    for w,v in polynomial.items():
        t=label(w)
        if t is not None:
            row[indices.index(t)]+=v
    return row


def equations():
    # From 128 q(X,Y) = 3 sum_P chi(P,X) q(P, P+X+Y).
    for w in combinations_with_replacement(range(5),7):
        if sum(t in (1,2,4) for t in w)>2:
            continue
        poly={():3}
        for t in w:
            x,y=((0,0),(1,1),(1,0),(0,1),(1,2))[t]
            local=Counter()
            for p in range(4):
                local[(tag(p,p^x^y),)]+=(-1)**phi(p,x)
            poly=times(poly,local)
        row=fold(poly)
        if label(w) is not None:
            row[indices.index(label(w))]-=128
        yield row


def primitive(c):
    g=gcd(*c)
    return [x//g for x in c] if g>1 else c


def reduce(c,pivots):
    for i in sorted(pivots,reverse=True):
        if c[i]:
            y=pivots[i]
            c=primitive([z*y[i]-v*c[i] for z,v in zip(c,y)])
    return c


def basis():
    pivots={}
    for row in equations():
        y=reduce(row,pivots)
        if any(y):
            i=max(j for j,z in enumerate(y) if z)
            check(i!=unit,'normalization would vanish')
            pivots[i]=y
    check((len(indices),len(pivots))==(56,37),'incorrect dimension')
    return pivots


def pair_word(p,q,x):
    # Apply conjugate(phi) * P tensor Q tensor (P xor Q) to a 3-bit ket.
    # Only the three equal patterns and six permutations of XYZ occur.
    phase=-phi(p,q)
    y=x
    for i,z in enumerate([p,q,p^q]):
        bit=4>>i
        if z in (1,2):
            y^=bit
        if z==2:
            phase+=1
        if z in (2,3) and (x&bit):
            phase+=2
    check(phase%2==0,'imaginary local coefficient')
    return y, (1 if phase%4==0 else -1)


@lru_cache(maxsize=None)
def local_rows(perm,flip):
    # A local permutation on the right followed by spin transpose at slot 0.
    m=[[[0]*5 for j in range(8)] for i in range(8)]
    for x in range(8):
        k=sum((x>>(2-y)&1)<<(2-i) for i,y in enumerate(perm))
        for p,q in product(range(4),repeat=2):
            y,r=pair_word(p,q,k)
            a,b=y,x
            if flip:
                a=(y&3)|((x&4)^4)
                b=(x&3)|((y&4)^4)
                if (x^y)&4:
                    r=-r
            m[a][b][tag(p,q)]+=r
    vs=[{1:1,2:-1},{1:1,2:1,4:-2},{0:1}]
    def matrix(u,v):
        coeff=Counter()
        for x,a in vs[u].items():
            for y,b in vs[v].items():
                for j,r in enumerate(m[x][y]):
                    if r:
                        coeff[j,]+=a*b*r
        return dict(coeff)
    return [matrix(i,j) for i in range(2) for j in range(2)]+[matrix(2,2)]


@lru_cache(maxsize=None)
def monomial(perm,flip,tup):
    f={():1}
    for n,m in zip(tup,local_rows(perm,flip)):
        for _ in range(n):
            f=times(f,m)
    return fold(f)


@lru_cache(maxsize=None)
def amplitudes(r,k):
    ans=[]
    for bits in product((0,1),repeat=r):
        if any(bits[2*i]==bits[2*i+1] for i in range(k)):
            continue
        ans.append((bits,sum(bits[2*k:]),(-1)**sum(bits[:2*k:2])))
    return ans


I=(0,1,2)
P=(1,0,2)
R=(2,1,0)
ops={'a':[(1,I)],'b':[(1,P)],
     'c':[(8,I),(-3,P),(-3,R),(1,(1,2,0)),(1,(2,0,1))]}


@lru_cache(maxsize=None)
def polynomials(r,k):
    # Expand the testing vector, independently of the determinant method.
    patterns=Counter()
    for a,i,u in amplitudes(r,k):
        for b,j,v in amplitudes(r,k):
            codes=tuple(2*x+y for x,y in zip(a,b))
            m=tuple(codes.count(h) for h in range(4))+(7-r,)
            patterns[i,j,m]+=u*v
    return {p:v for p,v in patterns.items() if v}


def form(which,r,k,vec):
    check(which in ops and 0<=2*k<=r<=7 and len(vec)==r-2*k+1,'probe')
    check(all(type(x) is int for x in vec),'integer probe')
    result=[0]*len(indices)
    for (i,j,pat),c in polynomials(r,k).items():
        for s,g in ops[which]:
            row=monomial(g,which!='a',pat)
            weight=vec[i]*vec[j]*s*c
            result=[x+weight*y for x,y in zip(result,row)]
    # Scale to match the discovery convention for the normalized local
    # basis and the k alternating pairs of sites.
    check(all(x%2**k==0 for x in result),'wedge power')
    check(all(type(z) is int for z in result),'noninteger probes')
    return [x//2**k*6**7 for x in result]


def objectives():
    def row(weights):
        return [F(weights.get(i,0)) for i in indices]
    def shadow(t):
        m={}
        for j in range(8):
            f=sum((-1)**(i+j)*comb(j,i)*comb(7-j,t-i)*3**(t-i)
                  for i in range(t+1))
            m[(0,0,j,0)]=F(3*f*comb(7,j)*3**j,128)
        return row(m)
    a=(0,0,1,0)
    b=(0,0,2,0)
    return {'a':row({a:21}), 'b':row({b:189}), 's':shadow(0),'t':shadow(1),
            'v':row({a:84,b:378}),
            'w':row({(0,1,1,0):-6*21*9,(1,1,1,0):-6*35*27})}


# A tagged error is the identity or one of the 21 single-site Paulis.
errors=[(0,)*7]+[tuple(v if j==i else 0 for j in range(7))
                   for i in range(7) for v in (1,2,3)]
caps={'p':F(64,100),'q':F(56,100),'r':F(53,100)}


@lru_cache(maxsize=None)
def row_product(slot):
    x,y=slot
    local=Counter()
    for p in range(4):
        r=p^x^y
        local[(tag(p,r),)]+=(-1)**(phi(p,x)+int(r!=0))
    return dict(local)


@lru_cache(maxsize=None)
def tagged_entry(kind,slots):
    if kind=='gM':
        return fold({tuple(tag(x,y) for x,y in slots):1})
    check(kind in ('gB','gS'),'unknown marked test')
    poly={():1}
    for slot in slots:
        poly=times(poly,row_product(slot))
    return fold(poly)


def marked_form(name,which,r,k,vec):
    h=caps[name]
    if which=='boot':
        check(name in ('p','q') and (r,k,vec)==(0,0,[1]),'invalid scalar test')
        # sum_{21 remaining eigenvalues x} (h-x)(x-c)^2, at t=1,
        # with an allowance for how far t can be below one.
        v=objectives()['v']
        neg=objectives()['w']
        c=F(1,50)
        return [(h+2*c)*a+b+int(j==unit)*(-(h+1)*(1+2*c)+c*c*(21*h-1)+F(1,2000))
                for j,(a,b) in enumerate(zip(v,neg))]
    check(0<=r<=7 and len(vec)==22 and k==0 and all(type(x) is int for x in vec),
          'marked probe')
    w=(1,)*r+(0,)*(7-r)
    total=[0]*len(indices)
    for i,x in zip(errors,vec):
        for j,y in zip(errors,vec):
            if not x*y:
                continue
            a=tuple(p^q for p,q in zip(i,w))
            b=tuple(p^q for p,q in zip(j,w))
            slots=tuple(sorted(zip(a,b)))
            weight=x*y*(h if i==j else -1)
            if which=='gB':
                weight*=(-1)**sum(phi(p,q) for p,q in zip(i,j))
            t=tagged_entry(which,slots)
            total=[z+weight*u for z,u in zip(total,t)]
    return total


limits={'a':135405,'b':700712,'s':58858,'t':245396,'v':1410660,'w':890365,
        'p':1340000,'q':1322000,'r':1811000}


def bound(name,terms,pivots):
    obj=objectives()
    if name in ('p','q'):
        target=[x+F(21,40)*y for x,y in zip(obj['v'],obj['a'])]
    elif name=='r':
        target=[F(73,100)*x+F(1213,4000)*y+z for x,y,z in zip(obj['v'],obj['a'],obj['w'])]
    else:
        target=obj[name]
    for (sector,r,k),vec,t in terms:
        c=F(t)
        check(c>0,'nonpositive coefficient')
        if sector in ops:
            row=form(sector,r,k,vec)
        else:
            check(name in caps,'unexpected marked term')
            row=marked_form(name,sector,r,k,vec)
        target=[x+c*y for x,y in zip(target,row)]
    # Preserve the scale of the tested expression during rational elimination.
    for i in sorted(pivots,reverse=True):
        row=pivots[i]
        c=target[i]/row[i]
        target=[x-c*y for x,y in zip(target,row)]
    check(all(z==0 for i,z in enumerate(target) if i!=unit),'nonconstant remainder')
    return target[unit]


def main():
    pivots=basis()
    data=json.loads(Path(__file__).with_name('three.json').read_text())
    check(set(data)==set(limits),'missing witnesses')
    for key,limit in limits.items():
        b=bound(key,data[key],pivots)
        check(0<b<F(limit,10**6),'target missed '+key)
        print(key,len(data[key]),'probes, upper rounded upward to billionths',
              -((-b*10**9)//1),flush=True)


if __name__=='__main__':
    main()
