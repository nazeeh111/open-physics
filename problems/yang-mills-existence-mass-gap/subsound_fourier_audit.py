"""Exact Fourier and continuous-kernel controls for the corrected subsound plan."""
from fractions import Fraction as F
from itertools import product
from math import comb

G=list(product(range(3),repeat=3))
N=len(G)
O=(0,0,0)
def dot(h,x):
    return sum(a*b for a,b in zip(h,x))
def c3(k):
    return F(1) if not k%3 else F(-1,2)
def cosine(h,x):
    return c3(dot(h,x))
def symbol(x):
    # A polynomial positive for all positive real arguments, even under
    # inversion of x, with signed coefficients and distinct frequencies.
    u=F(1+sum(a!=0 for a in x),7)
    return [u,-u,2*u]
def kernel(m,h):
    return F(comb(2*m,m+h),4**m)
def flip(x):
    return tuple((-u)%3 for u in x)

checks=fail=cont=0
for l in range(1,6):
    vals={x:[z*l for z in symbol(x)] for x in G}
    for j in range(3):
        vals[O][j]=sum(abs(p[j]) for p in vals.values())
        a={x:p[j] for x,p in vals.items()}
        d={h:sum(a[x]*cosine(h,x) for x in G)/N for h in G}
        assert all(d[h]>=0 and d[h]==d[flip(h)] for h in G)
        for x in G:
            val=sum(d[h]*cosine(h,x) for h in G)
            assert val==a[x]
            q=sum((d[h]//1)*cosine(h,x) for h in G)
            assert 0<=q+N-a[x]<=2*N
            fail+=q<a[x]
            checks+=1
        for m in (1,2,3):
            for h in product(range(-m,m+1),repeat=3):
                z=F(1)
                for hj in h:
                    z*=kernel(m,hj)
                t=sum(a[x]*cosine(h,x) for x in G)*z
                assert t>=0 and t==N*z*d[tuple(hj%3 for hj in h)]
                cont+=1
for m in range(1,20):
    for x in range(3):
        z=sum(c3(h*x)*kernel(m,h) for h in range(-m,m+1))
        assert z==(F(1) if x==0 else F(1,4)**m)
# k≈V^(3/4) gives exponents 3/4, 2-2(3/4), 2-2/3.
assert 0<2-2*F(3,4)<1<2-2*F(1,3)
assert 3<2**2
print(checks,"exact finite-group coefficients with",fail,"uncompensated failures,",
      cont,"kernel coefficients and",19*3,"cosine powers")
