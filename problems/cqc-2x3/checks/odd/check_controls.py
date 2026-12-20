"""Independent binomial-shift Bernstein transform and lower bounds.
Uses the supplied power polynomials. Run with python3 -B check_controls.py.
"""
from fractions import Fraction as F
from math import lcm,comb
from functools import cache
from itertools import product
from collections import defaultdict
from pathlib import Path
import sys,json,gzip
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
import square

@cache
def shift(lo,hi,n):
    # Expand first at lo in the coordinate r=(x-lo)/(hi-lo).
    # Control number i for r^j is (i choose j)/(n choose j).
    den=lcm(lo.denominator,hi.denominator)
    a=int(den*lo)
    b=int(den*(hi-lo))
    D=lcm(*(comb(n,j) for j in range(n+1)))
    tab=[]
    for k in range(n+1):
        col=[]
        for i in range(n+1):
            num=sum(comb(k,j)*a**(k-j)*b**j*comb(i,j)*(D//comb(n,j)) for j in range(min(k,i)+1))
            if num:col.append((i,num*den**(n-k)))
        tab.append(col)
    return D*den**n,tab

def controls(p,box,n):
    den=lcm(*(x.denominator for x in p.d.values()))
    terms={m:int(x*den) for m,x in p.d.items()}
    for axis in range(len(box)):
        d,tab=shift(*box[axis],n[axis])
        den*=d
        out=defaultdict(int)
        for powers,v in terms.items():
            for i,x in tab[powers[axis]]:
                out[powers[:axis]+(i,)+powers[axis+1:]]+=v*x
        terms=out
    return terms,den

def scalar():
    for rev in [False,True]:
        p=square.scalar(*(square.var(3,i) for i in range(3)),rev)
        n=(40,42 if rev else 40,4)
        assert p.degree()==n
        todo=[(F(-1),F(1))]
        leaves=[]
        while todo:
            a,b=todo.pop()
            coeff,d=controls(p,[(F(0),F(1,4)),(F(1,5),F(1,4)),(a,b)],n)
            low=min(coeff[i] for i in product(*(range(m+1) for m in n)))
            if low<=0:
                assert b-a>F(1,512)
                todo.extend([(a,(a+b)/2),((a+b)/2,b)])
            else:leaves.append((a,b,F(low,d)))
        print('scalar',rev,'lower',float(min(z for a,b,z in leaves)),'leaves',[(float(a),float(b)) for a,b,z in sorted(leaves)],flush=True)

def rectangle(k):
    p,box,_=square.cases(k)
    n=23
    corner=[]
    for i in range(3,-1,-1):
        with gzip.open(ROOT/f'box{k}-{i}.json.gz','rt') as f:
            target=json.load(f,parse_float=F)['target']
        corner.append([F(q,target['common']) for q in target['coeffs']])
    grid=[controls(r,box,(n,n)) for r in p]
    weight=[1,1,6,F(613,100)]
    def margin(i,j):
        def residual(h):
            a,b,c,d=(q[h] for q in corner)
            v=(a*(n-i)*(n-j)+b*(n-i)*j+c*i*(n-j)+d*i*j)/(n*n)
            tab,den=grid[h]
            return F(tab[i,j],den)-v
        p=[residual(i) for i in range(16)]
        q=[residual(i) for i in range(16,32)]
        e=[residual(i) for i in range(32,37)]
        assert e[0]==e[1]==0
        lower=min(p[0],p[5],e[4])-40*(abs(e[2])+abs(e[3]))
        for a,b in product(range(4),repeat=2):
            idx=4*a+b
            if a!=b: lower-=weight[a]*weight[b]*(abs(p[idx])+abs(q[idx]))
            else:
                lower-=weight[a]**2*max(q[idx],0)
                if a>=2:lower-=weight[a]**2*max(-p[idx],0)
        return lower
    low,i,j=min((margin(i,j),i,j) for i,j in product(range(n+1),repeat=2))
    assert low>=F(1,4000)
    print('box',k,'minimum floor in units of 10^-9',low*10**9//1,'at',i,j,flush=True)
if __name__=='__main__':
    scalar()
    for k in [23,24,25]:rectangle(k)
