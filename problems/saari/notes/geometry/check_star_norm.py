"""Cubic norm for the imaginary part of tr(L)^2 times conjugate(det(L)/M)."""
from math import factorial,prod
from itertools import product
from collections import defaultdict
if not __debug__:
    raise RuntimeError("Assertions are required")
from math import comb
def raw(d):
    s=[sum(d)-v for v in d]
    h=d[0]*d[1]+d[1]*d[2]+d[2]*d[0]
    g=[x*y*y for x,y in zip(d,s)]
    F=[prod(g)//u for u in g]
    c={}
    for i,j in product(range(3),repeat=2):
        if i==j:c[i,j]=(s[i]**3*F[i]*F[i],0)
        else:
            z=d[3-i-j];a=F[i]*F[j]
            c[i,j]=((3*h-z*z)*z*a,(h-3*z*z)*(1 if j==(i+1)%3 else -1)*a)
    coeff=[[0]*3 for _ in range(3)]
    for i,j,k in product(range(3),repeat=3):
        a,b=c[i,(k+1)%3];u,v=c[j,(k+2)%3];value=a*v+b*u
        for l in((i+1)%3,(i+2)%3):
            for o in((j+1)%3,(j+2)%3):
                counts=[(k,l,o).count(y) for y in range(3)]
                z=value
                for y,n in enumerate(counts):
                    if n==3:z*=F[y]
                coeff[counts[0]%3][counts[1]%3]+=z
    # Homogeneous coefficient of x^i y^j z^(-i-j mod 3).
    # Norm first in x, keeping the exponent of z as well.
    def mul(a,b):
        out={}
        for n,x in a.items():
            for m,y in b.items():
                v=x*y
                p,q=n[0]+m[0],n[1]+m[1]
                if p>=3:v*=F[1]
                if q>=3:v*=F[2]
                t=(p%3,q%3)
                out[t]=out.get(t,0)+v
        return out
    A,B,C=({(j,(-i-j)%3):v for j,v in enumerate(row)} for i,row in enumerate(coeff))
    xnorm=defaultdict(int)
    for a,b,c,k in [(A,A,A,1),(B,B,B,F[0]),(C,C,C,F[0]**2),(A,B,C,-3*F[0])]:
        for p,t in mul(mul(a,b),c).items():xnorm[p]+=k*t
    assert all((j+k)%3==0 for j,k in xnorm)
    a=xnorm[0,0];b=xnorm[1,2];c=xnorm[2,1]
    N=a**3+b**3*F[1]*F[2]**2+c**3*F[1]**2*F[2]-3*a*b*c*F[1]*F[2]
    denom=prod(d)**18*prod(s)**48
    q,r=divmod(N,denom)
    assert not r,(d, r)
    return q

def interpolate(D=117):
    def line(v):
        top=[]
        for i in range(len(v)):
            k,r=divmod(v[0],factorial(i))
            assert not r
            top.append(k)
            v=[b-a for a,b in zip(v,v[1:])]
        a=[top.pop()]
        while top:
            u=len(top)-1
            a=[-u*a[0]+top.pop()]+[a[i-1]-u*a[i]for i in range(1,len(a))]+[a[-1]]
        return a
    rows=[]
    # Full square certifies degree in each variable.
    for b in range(D+1):
        rows.append(line([raw([a+b+1,b+1,1]) for a in range(D+1)]))
        if b%10==0: print("row",b,flush=True)
    grid=[line(list(v)) for v in zip(*rows)]
    coeff={(i,j):v for i,row in enumerate(grid) for j,v in enumerate(row) if v}
    print('nonzero',len(coeff),'degrees',min(i for i,j in coeff),min(j for i,j in coeff),min(i+j for i,j in coeff),max(i+j for i,j in coeff))
    assert len(coeff)==5385 and max(i+j for i,j in coeff)==117
    # Each binary form in u,v of degree j is transformed in both charts.
    def split(a):
        return [sum(a[l]*comb(l,i) for l in range(i,len(a))) for i in range(len(a))]
    right=[]
    for j in range(118):
        a=[grid[i][j-i]for i in range(j+1)]
        left=split(a[::-1])
        assert min(left)>=0
        if j==25: assert left[0]>0
        right.append(split(a))
    negative={(j,i)for j,row in enumerate(right)for i,v in enumerate(row)if v<0}
    assert negative=={(24,1),(25,1),(26,1)}
    for j in (24,25,26):
        a,b,c=right[j-1][2],right[j][1],right[j+1][0]
        assert a>0 and b*b<4*a*c
        print('positive quadratic at degree',j,'4ac-b^2 =',4*a*c-b*b)
    for x,y,z in [(13,7,5),(14,2,1),(31,5,4)]:
        assert raw([x,y,z])==sum(v*(x-y)**i*(y-z)**j*z**(D-i-j)for(i,j),v in coeff.items())
    print("PASS imaginary part cannot vanish at three distinct d_i")
if __name__=="__main__":
    interpolate()
