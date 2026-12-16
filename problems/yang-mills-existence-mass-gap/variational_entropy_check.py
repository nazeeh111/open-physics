"""Finite controls for conditional entropy, row counts and overlapping slabs.

The tests use the natural logarithm. Uniform finite Haar normalization
cancels in each entropy difference below. Probabilities are exact rational
numbers and entropy inequalities are evaluated in double precision.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import log

def marg(law, f):
    out = defaultdict(Q)
    for w, p in law.items():
        out[f(w)] += p
    return out

def ent(law):
    return -sum(float(p)*log(p) for p in law.values() if p)

def kl(u, v):
    return sum(float(p)*log(p/v[x]) for x, p in u.items() if p)

def cost(law, ref, key):
    return kl(marg(law,key), marg(ref,key))

def first(w):
    return w[0]

rno=0
for k,l,a,t in product((2,3,8), (3,7), (1,3,11), (1,5,17)):
    # G is the first sign. Each window has one root and one auxiliary.
    conf=list(product((0,1),repeat=5))
    law={}
    for w in conf:
        p=Q(1,2)
        for x in (1,3):
            p*=Q(k if w[x]==w[0] else 1, k+1)
            p*=Q(l if w[x+1]==w[x] else 1, l+1)
        law[w]=p
    assert sum(law.values())==1
    q={w:p*(a if sum(w)%2 else 1)*(t if w[1]==w[3] else 1)
       for w,p in law.items()}
    z=sum(q.values())
    q={w:p/z for w,p in q.items()}
    for mode in (0,1,2,3):
        def em(w):
            return (w[1]^w[4],w[3]^w[2]) if mode==0 else (
                (w[0]^w[3],w[4]^w[2]) if mode==1 else
                (mode==2,mode==2))
        def gm(w):
            return first(w), em(w)
        def ex(w):
            return tuple(w[i] for i,j in ((1,0),(2,0),(3,1),(4,1)) if em(w)[j])
        # Kl given G,M relative to conditional given G alone.
        # The exceptional-coordinate list varies with M.
        qgm=marg(q,gm)
        qg=marg(q,first)
        mg=marg(law,first)
        qex=marg(q,lambda w:(gm(w),ex(w)))
        ext=defaultdict(Q)
        for g,e in qgm:
            for w,p in law.items():
                if w[0]==g:
                    vals=tuple(w[i] for i,j in ((1,0),(2,0),(3,1),(4,1)) if e[j])
                    ext[((g,e),vals)]+=p/mg[g]
        de=sum(float(p)*log(p/qgm[x]/ext[x,v]) for (x,v),p in qex.items())
        du=sum(float(p)*log(p/qex[gm(w),ex(w)]/(law[w]/mg[w[0]])
                           *ext[gm(w),ex(w)]) for w,p in q.items())
        dm=kl(q,law)-kl(qg,mg)+ent(qgm)-ent(qg)
        assert abs(de+du-dm)<2e-12 and min(de,du)>-1e-12
        left=(ent(marg(q,lambda w:(w[0],w[1])))+
              ent(marg(q,lambda w:(w[0],w[3])))-
              ent(marg(q,lambda w:(w[0],w[1],w[3])))-ent(qg))
        bad=sum(p*sum(em(w)) for w,p in q.items())
        right=(kl(q,law)+ent(marg(q,em))+
               (log(2*k/(k+1))+log(32))*bad+Q(1,8))
        assert -1e-12<=left<=right+1e-12
        rno+=1
print(rno,"joint entropy controls including random exceptional lists")

# If one permits the crossed comparison only within fixed M, a
# common bit M=G could drive an uncharged cost on all good roots.
for m in (3,5,12,80):
    e=Q(1,50)
    info=log(2)-ent({0:1-e,1:e})
    assert m*info > log(2)+2*m/100
    # Opposite G values contradict the actual crossed hypothesis.
    assert (1-e)**2 > e**2
print("4 failures when M is incorrectly held fixed in the crossed bound")

cnt=0
for L,den,w,T in product((3,4,7,11), (1,3,9), (1,2,4), (2,4,6)):
    if 2*w>L*den:continue
    for P in (32,44,52):
        n=P//L-1
        m=P//T
        k=L*den-2*w+1
        assert k>0 and L<=P-n*L<2*L
        accepted=0
        for shift in range(P*den):
            for i in range(m):
                s=(shift+i*T*den)%(P*den)
                if s<n*L*den and w<=s%(L*den)<=L*den-w:
                    accepted+=1
        assert accepted==m*n*k
        assert Q(accepted*n**3*L**3,m*P**4*den)==Q(n*L,P)**4*Q(k,L*den)
        cnt+=1
print(cnt,"slab counts with leftover periods and non-wrapping offsets")

# A continuously distributed shared coordinate gives +infinite MI
# even though its univariate Haar entropy is zero.
for b in range(1,16):
    joint={(j,j):Q(1,2**b) for j in range(2**b)}
    assert abs(ent(joint)-b*log(2))<1e-9
print("15 refinements on a shared continuous coordinate")
