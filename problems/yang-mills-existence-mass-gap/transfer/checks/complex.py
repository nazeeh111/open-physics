"""Independent finite checks for complex.tex. Python 3.11+, standard library.

No attempt to infer a limiting gap from numerical evidence. The exact
binomial identities test the obstruction. The optional source pass only
checks the stated signatures and pinned hashes, not the upstream proofs.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb,exp,expm1,log,log1p,pi,sqrt,cosh
from pathlib import Path
from argparse import ArgumentParser
import hashlib

def need(ok,why):
    if not ok:raise ArithmeticError(why)

def powers():
    # Cross matrix element between the two unit binomial vectors.
    # Discard the common positive ground-to-excited heat factor.
    cases=0
    for P in (4,8,12,20,40,80,160):
        for x in (Q(0),Q(1,3),Q(5,7),Q(1),Q(99999,100000)):
            plus=sum(comb(P,j)*x**j for j in range(P+1))/2**P
            minus=sum(comb(P,j)*(-x)**j for j in range(P+1))/2**P
            need(plus==((1+x)/2)**P and minus==((1-x)/2)**P,'signed amplitude')
            need(0<=minus<=Q(1,2)**P,'real suppression')
            cases+=1
    # Real bound for arbitrary words, including all D, versus an
    # imaginary shift pi P. Work in logarithms at large periods.
    examples=[]
    for P in (160,2048,10**5,10**8):
        L=exp(sqrt(log(P)))
        for m in (1,2,3,int(P/L),int(P/L)+1,P,P**2):
            need(m*L-P<=m*exp(sqrt(2*log(m+2))),'real arity bound')
        seam=-1+P*log1p(.5*expm1(-1/P))
        need(abs(seam+1.5)<=1/(7*P),'imaginary shift')
        examples.append(round(L+2*seam,4))
    print('Exact binomial cross checks',cases,'log numerator with the complex shift',examples)

def reflections():
    # An earlier idea omitted angular interpolation. Cutting at a
    # median imaginary gap can retain both nonreal gaps indefinitely.
    m=5
    marks=[1,4]
    for _ in range(12):
        a=marks[0]
        new=2*(m-a)
        reflected=sorted([m-z for z in marks if z>a]+
                         [new-(m-z) for z in marks if z>a])
        need(reflected==[1,new-1] and new-2==2*(m-2),'reversed cut')
        m,marks=new,reflected
    print('Rejected the length bound for a repeated median cut. Terminal length',m)
    # Verify the angular recurrence, Chernoff bound and harmonic majorant.
    count=0
    for m in (1,2,17,63):
        for ratio in (1,2,200,10**7):
            h=pi/2-1/(2*ratio)
            levels=[Q(1)]+[Q(0)]*m
            n=0
            while 2**m*Q(3,4)**n>Q(1,4*ratio):
                levels=[Q(1)]+[(levels[i-1]+levels[i])/2 for i in range(1,m+1)]
                n+=1
            for i in range(m+1):
                need(levels[i]==Q(sum(comb(n,k) for k in range(i,n+1)),2**n),'binomial angle')
                need(h*float(levels[i])>=pi/2-1/ratio,'coverage')
                count+=1
    for a in (1/16,1/32,1/128,1/1024):
        for j in range(1001):
            y=j/50
            need(exp(a*(log(32)+4*y))<=1+32*a*cosh(y),'growth on edge')
    print('Angle assignments',count,'tested against binomial tails and 4004 boundary values')

def stopped():
    # Correlated signs X,Y have different reveal times. The
    # final product is computed only on names not yet removed.
    signs=(-1,1)
    law={(x,y,z):Q((2+x)*(4+x*y)*(3+y*z),4*8*6)
          for x,y,z in product(signs,repeat=3)}
    need(sum(law.values())==1,'mass')
    def avg(fn,prefix):
        row={s:w for s,w in law.items() if s[:len(prefix)]==prefix}
        return sum(w*fn(s) for s,w in row.items())/sum(row.values())
    def raw(names,prefix):
        def f(s):
            v=1
            for i in names:v*=s[i]
            return v
        return avg(f,prefix)
    # The remaining set is random. Every name taken out is already
    # measurable, so the local error is zero for this filtration.
    def value(prefix,remaining):
        if not remaining:return Q(1)
        if len(prefix)==3:return raw(remaining,prefix)
        ans=0
        for t in signs:
            v=prefix+(t,)
            hit={j for j in remaining if j<len(v) and (t>0 or j==0)}
            leftover=remaining-hit
            need(raw(remaining,v)==raw(hit,v)*raw(leftover,v),'peeling')
            ans+=avg(lambda s:int(s[len(prefix)]==t),prefix)*raw(hit,v)*value(v,leftover)
        return ans
    for flags in product((0,1),repeat=3):
        subset={i for i,v in enumerate(flags) if v}
        need(value((),subset)==raw(subset,()),'tower')
    need(raw({0},())*raw({1},())!=raw({0,1},()),'naive separate expectations')
    print('All eight selected subproducts checked. Separate unconditional multiplication rejected.')

def source(where):
    src=where/'november'
    files={p:sha for sha,p in (line.split(maxsplit=1) for line in
           (src/'SOURCES.sha256').read_text().splitlines() if line.strip())}
    tests={'MergeProof/West/Sylva':['lemma Geyser.sylvan','hm:Occupancy','hz:Drake','Served (B! i)'],
           'MergeProof/Accent':['def Loci','def Towed','Hit S b a e u','wordsPrice w v','def Served'],
           'MergeProof/Paddle':['structure Drake','s.val.card','M^2 ≤ separation'],
           'Ac/Tree':['def Hit','∀ x : Site n'],
           'Bid/Craft':['.block_odd i']}
    for name,terms in tests.items():
        rel='lean/YM/'+name+'.lean'
        body=(src/rel).read_bytes()
        need(hashlib.sha256(body).hexdigest()==files[rel],name)
        for t in terms:need(t in body.decode(),(name,t))
    print('Pinned November signatures checked in',len(tests),'files.')

if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('--sources',type=Path)
    args=p.parse_args()
    powers()
    reflections()
    stopped()
    if args.sources:source(args.sources)
