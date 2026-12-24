"""Audit the quantitative use of purity by full Walsh transforms.

Use the symmetrized functional returned by the main check. Verify its
restriction without using the algorithm that chose the completions.
Check the support of the whole functional in the fourth slot, allowing
both parities and all orderings on the five marked sites.
"""
from pathlib import Path
from fractions import Fraction
from math import factorial, prod, lcm
from collections import Counter,defaultdict
from itertools import product
import sys,json,gzip

base=Path(__file__).resolve().parents[1]/'checks'
sys.path.insert(0,str(base))
import five
import impurity

def check(ok):
    if not ok:raise ValueError('restriction audit')

def permutations(w):
    return 120//prod(factorial(z)for z in Counter(w).values())

def split(w):
    # Relabel by the first three row bits, forcing bit 2 to zero.
    prefix=[];bits=[]
    for t in w:
        r=255-t if t&64 else t
        prefix.append(r&119)
        bits.append((r&136)//8)
    return tuple(prefix),tuple(bits)

def walsh(v):
    z=v.copy();width=1
    while width<len(z):
        for i in range(0,len(z),2*width):
            for j in range(i,i+width):
                a,b=z[j],z[j+width]
                z[j]=a+b;z[j+width]=a-b
        width*=2
    return z

def transform(S):
    variables={(w,a):x for (w,a),x in S.items() if x}
    den=lcm(*(x.denominator*permutations(w)for (w,a),x in variables.items()))
    prefixes=set()
    for w,a in variables:prefixes.add((tuple(sorted(split(w)[0])),a))
    seen=set();cnt=Counter()
    for p,a in prefixes:
        cost=sum(3 in five.four.LETTERS[j] for j in five.PAIRS[a])
        possibilities=[]
        for x in p:
            d=(x>>4).bit_count()-(x&7).bit_count()
            check(abs(d)<=1)
            if d:cost+=1
            possibilities.append((0,136) if not d else (8,) if d>0 else (128,))
        vals=[]
        for q in product(*possibilities):
            w=bytes(sorted(min(u+v,255-u-v)for u,v in zip(p,q)))
            t=variables.get((w,a),Fraction())
            x=t*den/permutations(w)
            check(x.denominator==1)
            vals.append(x.numerator)
            if x:seen.add((w,a))
        for h,value in enumerate(walsh(vals)):
            if value:
                k=cost+h.bit_count()
                check(k in (1,2))
                cnt[k]+=1
    check(len(seen)==len(variables))
    print('Fourth-slot coefficients',dict(cnt),'on',len(seen),'nonzero terms',flush=True)

def restriction(raw,S,cert):
    index,reps,words=raw
    out=Counter()
    for (w,a),x in S.items():
        k=index.get((w,a),0)
        if k:out[abs(k)-1]+=x if k>0 else -x
    t=cert['coeff'][-7474:]
    for (_,v),m in zip(five.equations(*raw,parts=('pure',)),t,strict=True):
        for j,x in v:out[j]-=m*x
    check(not any(out.values()))
    # Do not use the signed orbit sizes as multiplicities for this norm.
    # Count the copies on the two spectator sites separately.
    weights=(16,)+(48,)*6+(96,)*7
    norm=Fraction()
    for (w,a),v in S.items():
        i,j=five.PAIRS[a]
        size=(1 if i==j else 2)*weights[i]*weights[j]
        norm+=v*v/(32*permutations(w)*size)
    print('Weighted norm',norm,flush=True)
    check(norm == Fraction(12621424347183987655802764632371792349384480075776,405))
    L=cert['negative']
    # An independent rearrangement of the last two strict inequalities.
    check(cert['squared']*16<3456*3397386240*L*L)
    check(3*norm<10**11*82944*L*L)

if __name__=='__main__':
    cert=five.load()
    raw=five.variables()
    _,S=impurity.build(raw,cert)
    restriction(raw,S,cert)
    transform(S)
    print('Restriction and both-parity support verified.')
