"""Exact center-sector kernel, seam and support tests (standard library)."""
from fractions import Fraction as Q
from itertools import product

def mul(a,b):
    w,x,y,z=a
    e,f,g,h=b
    return (w*e-x*f-y*g-z*h,w*f+x*e+y*h-z*g,
            w*g-x*h+y*e+z*f,w*h+x*g-y*f+z*e)
def inv(a):
    w,x,y,z=a
    return (w,-x,-y,-z)
def sq(a,b):
    return sum((x-y)**2 for x,y in zip(a,b))
def comb(a,b,t):
    return mul(mul(a,b),inv(t))

def local():
    I=(1,0,0,0)
    x=(0,1,0,0)
    y=(0,0,1,0)
    d=(Q(3,5),Q(4,5),0,0)
    e=(Q(5,13),0,Q(12,13),0)
    g=(I,x,y,d,e)
    checks=zero=nonzero=0
    for a,b,T,U,V,M in product(g,repeat=6):
        left=comb(a,M,a)
        right=comb(b,M,b)
        Ua=mul(left,U)
        Vb=mul(right,V)
        assert mul(inv(left),Ua)==U and mul(inv(right),Vb)==V
        old=sq(mul(T,V),mul(U,T))
        new=sq(mul(T,Vb),mul(Ua,T))
        err=sq(mul(mul(inv(a),T),b),I)
        assert new<=2*old+8*err
        checks+=1
        if err==0:
            assert new==old
            zero+=1
        nonzero+=new>old
    return checks,zero,nonzero

def harmonic():
    # Symmetric random walk K on two labels. A good subkernel W can
    # be non-stochastic. K(x,y) >= a * W(x,y+z) for both z.
    n=miss=0
    for i in range(2,17):
        t=Q(1,i)
        for j in range(1,9):
            u=Q(j,16)
            for h in range(1,8):
                v=t*Q(h,8)
                if u+v>Q(1,2):
                    continue
                W=(1-t-u,t-v)
                if min(W)<0:
                    continue
                a=min(1,t/max(W))
                K=(1-t,t)
                assert all(x>=a*z for x in K for z in W)
                assert abs(1-2*t)<=1-a/2
                miss+=abs(1-2*t)>1-2*a
                n+=1
    return n,miss

def support():
    count=wind=local=0
    for q in range(2,6):
        for R in range(1,5):
            for mask in range(1<<R):
                exact=False
                for v in product(range(q),repeat=R):
                    if all((v[i]-v[(i+1)%R])%q==(i==R-1)
                           for i in range(R) if (mask>>i)&1):
                        exact=True
                        break
                assert exact==(mask!=(1<<R)-1)
                count+=1
                wind+=not exact
                local+=exact
    return count,wind,local

if __name__=="__main__":
    print("quaternion seam comparisons, zero gauge errors, genuine increases",*local())
    print("binary character contractions and doubled-subtraction failures",*harmonic())
    print("support cocycles, winding obstructions, exact restrictions",*support())
