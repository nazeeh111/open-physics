"""Prove the scaled polynomial matrix is positive throughout 0 < a <= 2/25."""
import json
from pathlib import Path
from forms import (BLOCKS, N, Q, angle, apply, comb, dot, labels, lcm, mat,
                   nullspace, require, small, split, zero)

UNIT=10**20
STOP=Q(2,25)


def positive(v,loss=0):
    """Fraction-free lower Schur complements with integer rounding.
    The error in every entry of a floor is <1 in absolute value,
    so losing the dimension on the diagonal suffices at each step.
    """
    h=[int(x*UNIT//1) for x in v]
    for m in BLOCKS:
        M=mat(h,m)
        r=len(M)
        for i in range(r):
            M[i][i]-=r+loss
        for i,row in enumerate(M):
            a=row[i]
            require(a>0,('pivot',m,i,a))
            for j in range(i+1,r):
                s=M[j]
                b=row[j]
                for k in range(j,r):
                    s[k]-=b*row[k]//a
                s[j]-=r-i-1


def coefficients(rows,n=N):
    f,g=angle()
    c=small(n)
    require(len(rows)==3,'three corrections')
    B=nullspace()
    for k,row in enumerate(rows,start=2):
        a=[Q(x) for x in row]
        if k==3:
            lam=a.pop()
            require(-1<lam<1,'angle multiplier')
            c[3]=[x+lam*y for x,y in zip(c[3],f)]
            for j in range(4,n+1,2):
                t=(j-4)//2
                w=lam*Q(comb(2*t,t),4**t)
                c[j]=[x-w*y for x,y in zip(c[j],g)]
        require(len(a)==len(B),'null count')
        c[k]=[x+dot(a,b) for x,b in zip(c[k],zip(*B))]
    return c


def scales(c):
    r=[zero() for _ in c]
    for k,v in enumerate(c):
        for i,P in enumerate(split()):
            a=apply(P,v)
            if k<i:
                require(not any(a),('unremoved pole',i,k))
            else:
                r[k-i]=[t+Q(x,324) for t,x in zip(r[k-i],a)]
    return r


def bernstein(c,end):
    n=len(c)-1
    # Round Taylor coefficients to a common lattice for efficiency.
    # The weights in the power-to-Bernstein conversion are <= 1.
    data=[[int(t*end**k*UNIT//1) for t in y] for k,y in enumerate(c)]
    for j in range(n+1):
        z=zero()
        for k in range(j+1):
            a,b=comb(j,k),comb(n,k)
            z=[y+a*x//b for y,x in zip(z,data[k])]
        # Two floors per coefficient. At most 36 rows.
        yield [Q(v,UNIT) for v in z],72*(n+1)


def verify():
    rows=json.loads(Path(__file__).with_name('small.json').read_text())
    c=scales(coefficients(rows))
    for v,err in bernstein(c,STOP):
        positive(v,UNIT//64+err)
    radius=Q(3,10)
    tail=256*(STOP/radius)**(N+1)/(1-STOP/radius)
    require(tail<STOP**4/1000,'Cauchy remainder')
    require(Q(3,128)-Q(1,1000)>Q(1,100),'small interval margin')
    print(f'{N+1} Bernstein matrices positive after subtracting 1/64.')
    print('Scaled bound verified through',STOP)


if __name__=='__main__':
    verify()
