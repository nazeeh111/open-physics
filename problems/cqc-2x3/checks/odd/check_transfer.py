"""Exact comparison of all 37 transfer polynomials with explicit 3 by 3 matrices.
Variables 0..8 are Hermitian T's Weyl coordinates. 9..11 and 12..14
are the score coordinates. Coefficients are integer pairs a+b*omega.
Run with python3 -B check_transfer.py.
"""
from itertools import product, combinations_with_replacement
from collections import defaultdict
from functools import reduce
from fractions import Fraction as F
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import verify_scaled as packet

triples=range(3)
indices=list(product(triples,repeat=2))
ZETA=[(1,0),(0,1),(-1,-1)]
scale=3456

def plus(*args):
    result={}
    for p in args:
        for k,(a,b) in p.items():
            x,y=result.get(k,(0,0))
            result[k]=(x+a,y+b)
    return {k:r for k,r in result.items() if r!=(0,0)}
def times(k,p):
    return {m:(k*a,k*b) for m,(a,b) in p.items() if k}
def mul(p,q):
    r={}
    for m,(a,b) in p.items():
        for n,(c,d) in q.items():
            k=tuple(sorted(m+n))
            u,v=r.get(k,(0,0))
            r[k]=(u+a*c-b*d,v+a*d+b*c-b*d)
    return {k:v for k,v in r.items() if v!=(0,0)}
def mm(X,Y):
    return {(i,j):plus(*(mul(X[i,k],Y[k,j]) for k in triples)) for i,j in indices}
def jordan2(X,Y):
    P=mm(X,Y)
    Q=mm(Y,X)
    return {k:plus(P[k],Q[k]) for k in indices}
def trace(*args):
    A=reduce(mm,args)
    return plus(*(A[i,i] for i in triples))
def matrix(terms):
    # Weyl(a,b)=omega^(-ab/2) Z^a X^b, X shifts by +1.
    M={k:{} for k in indices}
    for v,a,b,wt in terms:
        for j in triples:
            i=(j+b)%3
            M[i,j][(v,)]=tuple(wt*y for y in ZETA[(a*i-2*a*b)%3])
    return M
T=matrix([(a+3*b,a,b,1) for a,b in indices])
A=matrix([(9+a,a,0,3) for a in triples])   # 2 U
B=matrix([(12+b,0,b,3) for b in triples])  # 2 V
D=mm(B,B)                                # 4 V^2
C=jordan2(A,B)                           # 8 C
AA=mm(A,A)
AC=jordan2(A,C)
BC=jordan2(B,C)
TT=mm(T,T)
norm=trace(TT)
W=[(A,2),(B,2),(D,4),(C,8)]

def direct(i):
    if i==36:
        skew=plus(trace(TT,D),times(-1,trace(T,B,T,B)))
        return times(scale//(4*4*27),mul(mul(norm,trace(AA)),skew))
    if i<32:
        x,y=W[(i%16)//4],W[i%4]
        sign=1 if i<16 else -1
    else:
        x,y=[(W[1],(AA,4)),(W[1],(AC,32)),(W[0],(BC,32)),(W[1],(BC,32))][i-32]
        sign=1
    X,sx=x
    Y,sy=y
    p=trace(TT,jordan2(X,Y))
    d=18*sx*sy
    if i>=16:
        p=plus(p,times(4,trace(T,X,T,Y)))
        d*=3
    assert scale%d==0
    return times(sign*(scale//d),mul(norm,p))

def flip_var(j,sa,sb):
    if j<9:
        return (j%3*sa)%3+3*((j//3*sb)%3)
    if j<12:
        return 9+((j-9)*sa)%3
    return 12+((j-12)*sb)%3
def labels(k):
    return tuple(v if v<9 else v-9 for v in k)
def orbit(k):
    return {tuple(sorted(flip_var(j,a,b) for j in k)) for a,b in product((-1,1),repeat=2)}
def compare_transfer():
    count=0
    for i in range(37):
        p=direct(i)
        out=defaultdict(int)
        packet.target(out,dict(common=1,coeffs=[int(i==j) for j in range(37)]),
            [1,F(3,2),F(3,2),F(1,40),4],1,scale)
        grouped=defaultdict(int)
        for k,(a,b) in p.items():
            group=orbit(k)
            assert b==0 and all(p[t]==(a,0) for t in group)
            grouped[labels(min(group))]+=a
            count+=1
        assert dict(grouped)=={k:v for k,v in out.items() if v},i
    print('Direct Weyl matrix products matched all 37 individual targets,',count,'nonzero coefficients before sign grouping.')
def compare_centers():
    # Independently generate all permitted translated multipliers and
    # compare their grouped coefficients in the packet order.
    direct=defaultdict(int)
    used=set()
    def weight(x):
        return x if x<9 else x-9 if x<12 else 3*(x-12)
    for obs in [A,B]:
        center=trace(TT,obs)
        assert all(a%9==0 and b==0 for a,b in center.values())
        for k in range(1,4):
            for q in combinations_with_replacement(range(9,15),k):
                if sum(l<12 for l in q)+(obs is A)>2:continue
                for pair in combinations_with_replacement(range(9),2):
                    mult=pair+q
                    if any(sum((weight(l)//j)%3 for l in mult)%3 for j in (1,3)): continue
                    col=defaultdict(int)
                    for powers,(a,b) in center.items():
                        col[labels(min(orbit(powers+mult)))]+=a//9
                    key=tuple(sorted((r,v) for r,v in col.items() if v))
                    if key in used:continue
                    used.add(key)
                    for r,v in key:direct[r]-=v*len(used)*scale
    assert len(used)==264
    out=defaultdict(int)
    packet.centers(out,list(range(1,265)),scale)
    assert dict(direct)==dict(out)
    print('All 264 distinct centering multipliers reproduce the weighted zero trace expansion.')
if __name__=='__main__':
    compare_transfer()
    compare_centers()
