"""Exact mixed-Gram controls with complex columns represented by pairs."""
from fractions import Fraction as F
from itertools import product

def minus(x,y): return tuple(a-b for a,b in zip(x,y))
def scale(c,x): return tuple(c*a for a in x)
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def real_power(r,k):
    return tuple(F(r)**j for j in range(k))

def ip(x,y):
    a,b=x
    c,d=y
    return (sum(i*k+j*l for i,j,k,l in zip(a,b,c,d)),
            sum(i*l-j*k for i,j,k,l in zip(a,b,c,d)))

def power(z,k):
    a,b=z
    x,y=F(1),F(0)
    out=[]
    for j in range(k):
        out.append((x,y))
        x,y=x*a-y*b,y*a+x*b
    return tuple(zip(*out))

def combinations(z,points):
    # Lagrange evaluation at z on a real Vandermonde basis.
    a,b=z
    n=len(points)
    p,q=(F(0),)*n,(F(0),)*n
    for x in points:
        u,v=F(1),F(0)
        for y in points:
            if y!=x:
                u,v=(u*(a-y)-b*v)/(x-y),(v*(a-y)+b*u)/(x-y)
        p,q=add(p,scale(u,real_power(x,n))),add(q,scale(v,real_power(x,n)))
    return p,q

tests=0
for n in range(2,9):
    real=[F(i,n+1) for i in range(1,n+1)]
    for a,b in product((F(1,4),F(1,3),F(1,2)),(F(1,8),F(1,5),F(1,4))):
        z=a,b
        c=power(z,n)
        r=combinations(z,real)
        assert c==r
        for y in real:
            d=power((y,F(0)),n)
            assert ip(c,d)==ip(r,d) and ip(d,c)==(ip(c,d)[0],-ip(c,d)[1])
            tests+=1

# Equal self-pairings leave mixed data undetermined.
u=((F(1),F(0)),(F(0),F(0)))
v=((F(0),F(1)),(F(0),F(0)))
assert ip(u,u)==ip(v,v) and ip(u,v)!=ip(u,u)
print(tests)
