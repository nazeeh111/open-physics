"""Check spectral records with independent projectors, principal minors and inertia.

This is an extra control. The complete proof is the exhaustive calculation
in spectral.cpp and nodes.py. Only Python's standard library is used here.
"""
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from nodes import data, require

N=30000
L=10**24
W=((2,0),(-1,1),(-1,-1))  # twice the three cube roots
LINES=tuple(data())


def line(k):
    if k==-1:return 0,5000
    d,r=divmod(k,10)
    z=2*r-9
    m,c,_=LINES[(abs(z)//2)*63+d]
    return (m if z>0 else -m),c


def build(v,u,x,y,z):
    # Sum the twelve scored rank-one projectors. The second basis
    # consists of (h,+h) and (h,-h) divided by sqrt(24).
    A=[[0]*6 for _ in range(6)]
    B=[[0]*6 for _ in range(6)]
    for j in range(3):
        k,l=line(v[j])
        a,b=line(u[j])
        for s in (1,-1):
            cell=j if s==1 else j+3
            A[cell][cell]+=24*(l+s*(k+z))
            h=[W[(i*j)%3] for i in range(3)]
            vec=h+[(s*r,s*t) for r,t in h]
            for i,(r,t) in enumerate(vec):
                for q,(p,f) in enumerate(vec):
                    A[i][q]+=(b+s*(a+x))*(r*p+3*t*f)
                    B[i][q]+=(b+s*(a+x))*(t*p-r*f)
        B[j][j+3]-=24*y
        B[j+3][j]+=24*y
    if v[0]==-1:
        for k in range(6):
            A[3][k]=A[k][3]=B[3][k]=B[k][3]=0
        A[3][3]=-64*N
    require(all((a|b)%4==0 for row,col in zip(A,B,strict=True)
                for a,b in zip(row,col,strict=True)))
    return [[(a//4,b//4) for a,b in zip(row,col,strict=True)]
            for row,col in zip(A,B,strict=True)]


def minors(H):
    # Laplace expansion over subsets of columns, last row first.
    # Coefficients are in increasing order of degree.
    work={():[(1,0)]}
    out=[]
    for i in range(6):
        nxt={}
        for S in combinations(range(6),i+1):
            R=[0]*(i+2)
            I=[0]*(i+2)
            for k,j in enumerate(S):
                s=(-1)**(i+k)
                a,b=H[i][j]
                for p,(r,t) in enumerate(work[S[:k]+S[k+1:]]):
                    R[p]-=s*(r*a-3*t*b)
                    I[p]-=s*(t*a+r*b)
                    if j==i:
                        R[p+1]+=s*r
                        I[p+1]+=s*t
            nxt[S]=list(zip(R,I,strict=True))
        work=nxt
        C=work[tuple(range(i+1))]
        require(all(t==0 for _,t in C) and C[-1]==(1,0))
        out.append([r for r,_ in C])
    return out


def right_sign(p,k):
    # Sign just to the right of the evaluation point.
    while p:
        y=0
        for a in reversed(p):y=k*y+a
        if y:return y<0
        p=[j*a for j,a in enumerate(p)][1:]
    raise ValueError("zero polynomial")


def above(P,k):
    # The LDL pivots are successive ratios of leading principal minors.
    # At k+epsilon no pivot vanishes. Count the negative pivots.
    signs=[False]+[right_sign(p,k) for p in P]
    return sum(a!=b for a,b in zip(signs,signs[1:]))


def up(x,y):
    return -((-x)//y)


# Independent upper and lower powers from Taylor's formula.
log_lo=693147180559945309417232
log_hi=log_lo+1
s=sum(F(2,(2*k+1)*3**(2*k+1)) for k in range(32))
require(log_lo<L*s<L*(s+F(9,4*65*3**65))<log_hi)


@cache
def power(k,upper):
    w,r=divmod(k,N)
    if r==0:
        return L<<w if w>=0 else (up(L,1<<-w) if upper else L>>-w)
    a=(log_hi if upper else log_lo)*r
    t=total=L
    for j in range(1,27):
        b=N*L*j
        t=up(a*t,b) if upper else (a*t)//b
        total+=t
    if upper:total+=1  # 2L/27! < 1
    if w>=0:return total<<w
    return up(total,1<<-w) if upper else total>>-w


def audit(row):
    require(len(row)==16)
    e=row[9:15];f=row[15]
    omit=row[0]==-1
    P=minors(build(row[:3],row[3:6],*row[6:9]))
    for i,k in enumerate(e[:2] if omit else e):
        require(above(P,k)<=i<above(P,k-1))
    a=power(e[0],True)+power(e[1],True)
    b=sum(power(k,True) for k in e[2:])
    for m,price in [(0,0)] if omit else [(0,0),(4,342000),(7,558000)]:
        require(a**(100-m)*b**m <= power(f-price,False)*L**99)


def check(lines):
    count=[0]*14
    r=0
    for s in lines:
        if s.startswith("audit "):
            count[r]+=1
            audit(list(map(int,s.split()[1:])))
        elif s.startswith("cover "):
            require(int(s.split()[1])==r)
            print("Audit row",r,"checked",count[r],"matrices",flush=True)
            r+=1
        else:require(s=="All spectral covers passed.")
    require(r==14 and all(count))
    print("Rechecked",sum(count),"spectra by leading minors",count,flush=True)
    return count


if __name__=="__main__":
    check(Path(sys.argv[1]).read_text().splitlines())
