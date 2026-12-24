"""Lift the 7474 purity-dependent tests before projecting the last copy."""
import sys,gzip,json
from pathlib import Path
if __name__=='__main__':sys.path.insert(0,str(Path(__file__).resolve().parent))
import five as ex
from axisfour import check
from itertools import combinations, combinations_with_replacement as cr,product
from functools import reduce
from operator import xor
from collections import Counter
from math import factorial,prod
from fractions import Fraction as F
def lifts():
    # Restore all fourth-slot completions, including the opposite parity.
    keep=[];change=[]
    for a,b in product(range(4),range(8)):
        d=a.bit_count()-b.bit_count()
        if d==0:keep.append(16*a+b)
        if abs(d)==1:change.append((16*a+b,128 if d<0 else 8))
    for k in (0,2):
        n=5-k
        for u,v in product(cr(keep,n),cr(change,k)):
            if reduce(xor,u+tuple(t for t,r in v)):continue
            tail=tuple(t+r for t,r in v)
            values=[]
            for bits in range(1<<n):
                t=[s+136*((bits>>j)&1) for j,s in enumerate(u)]+list(tail)
                w=bytes(sorted(map(ex.ax.axis,t)))
                check(reduce(xor,w) in (0,119),'first three parities')
                values.append(w)
            for mask in range(1<<n):
                weight=k+mask.bit_count()
                if weight>2:continue
                h=Counter();ext=Counter()
                for j,w in enumerate(values):
                    b=(-1)**((j&mask).bit_count())
                    if reduce(xor,w)==0:h[w]+=b
                    ext[w]+=b
                row=ex.ax.primitive(h)
                if row:
                    scale=h[row[0][0]]//row[0][1]
                    check(all(h[w]==scale*x for w,x in row),'restriction to common parity')
                    yield row,weight,scale,[(w,b)for w,b in ext.items() if b]

def build(raw,cert):
    index,reps,words=raw
    pp={row:i+43005 for i,(k,row) in enumerate(ex.equations(*raw,parts=('pure',)))}
    check(len(pp)==7474 and len(cert['coeff'])==50479,'purity row count')
    choices={}
    for row,k,scale,vals in lifts():choices.setdefault((row,k),(scale,vals))
    check(len(choices)==3030,'low functionals')
    T=Counter()
    for (row,k),(scale,vals) in sorted(choices.items()):
        for a,t in enumerate(ex.UCH):
            if k+t not in [1,2]:continue
            v=Counter()
            for w,r in row:
                i=index[w,a]
                if i:v[abs(i)-1]+=r*(1 if i>0 else -1)
            p=ex.ax.primitive(v)
            if p not in pp:continue
            j=pp.pop(p)
            h=scale*(v[p[0][0]]//p[0][1])
            check(h and all(v[i]*scale==h*r for i,r in p),'signed restriction')
            for w,b in vals:T[w,a]+=F(cert['coeff'][j]*b,h)
    check(not pp,'all fourth-slot tests lifted')
    def n(w,a):
        u,v=ex.PAIRS[a]
        return 32*factorial(5)//prod(factorial(r) for r in Counter(w).values())*(1+(u!=v))*256*prod(ex.HEIGHT[max(0,len(ex.four.LETTERS[i])-1)]for i in (u,v))
    L=cert['negative']
    # These twelve operations preserve the low-weight projection in slot 3.
    S=Counter()
    for g in ex.G:
        if g[3]!=3:continue
        for tr in [0,1]:
            m=ex.ax.mapping(g,g,tr);p=ex.action(g,tr)
            for (w,a),x in T.items():
                t,s=p[a]
                S[bytes(sorted(w.translate(m))),t]+=s*x/12
    R2=sum(x*x/n(w,a)for(w,a),x in S.items())
    check(R2>0 and R2==F(12621424347183987655802764632371792349384480075776,405),
          'squared dual norm')
    check(cert['squared']*16 < 3456*3397386240*L**2,'three quarters of the margin')
    check(147456*F(9,16)*L**2 > F(3,10**11)*R2,'impurity threshold')
    print('Squared dual norm',R2,flush=True)
    return T,S

if __name__=='__main__':
    build(ex.variables(),ex.load())
