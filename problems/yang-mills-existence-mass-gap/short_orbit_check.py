"""Exact algebraic checks for the short-Wilson review, not spectral evidence."""
from fractions import Fraction as F
from itertools import product

def add(a,b):
    return tuple(x+y for x,y in zip(a,b))
def scale(t,a):
    return tuple(t*x for x in a)
def sub(a,b):
    return add(a,scale(-1,b))
def norm2(a):
    return sum(x*x for x in a)
def grad(a):
    x,y=a
    return (y*y+1+2*x,2*x*y-1)
def value(a):
    x,y=a
    return x*y*y+x+x*x-y
def shifts():
    p=list(product([F(i,2) for i in range(-2,3)],repeat=2))
    beta=F(256)
    n=0
    stale=0
    for u,v,s in product(p,p,[-2,-1,1,2]):
        # Hessian infinity norm <= 4, spectral norm <=4.
        b=beta-4*abs(s)
        t=F(s)/(2*b)
        d=sub(u,v)
        h=add(grad(u),grad(v))
        z=sub(d,scale(t,h))
        E=s*(value(u)-value(v))-beta*norm2(d)/2
        assert E<=-b*norm2(z)/2+F(s*s,8*b)*norm2(h)
        for sign in (1,-1):
            vshift=sub(d,scale(t*sign,sub(grad(u),grad(v))))
            assert norm2(vshift)>=(1-4*abs(t))**2*norm2(d)
        stale+=E>-b*norm2(sub(d,scale(2*t,h)))/2+F(s*s,2*b)*norm2(h)
        n+=1
    assert stale>0
    return n,stale
def quaternion_product(u,v):
    a,b,c,d=u
    x,y,z,w=v
    return (a*x-b*y-c*z-d*w,a*y+b*x+c*w-d*z,a*z-b*w+c*x+d*y,a*w+b*z-c*y+d*x)
def invert(u):
    a,b,c,d=u
    return (a,-b,-c,-d)
def direct(w):
    y=(1,0,0,0)
    for v in w:
        y=quaternion_product(y,v)
    return y
def walks():
    unit=tuple(tuple(sign*(int(j==i)) for i in range(4)) for j in range(4) for sign in [-1,1])
    n=0
    stale=0
    for a,b,g,h in product(unit,repeat=4):
        # Updating two links on the left conjugates the second
        # displacement by the first old link, not by identity.
        new=direct([g,a,h,b])
        assert new==direct([g,a,h,invert(a),a,b])
        stale+=new!=direct([g,h,a,b])
        n+=1
    return n,stale
def scales():
    n=0
    ratios=0
    for R,c in product(range(1,151),range(1,16)):
        beta=(R**8*c)**2
        sb=R**8*c
        s=F(sb,R**2)
        m=sb*R
        error=F(m,beta)*(R*s**2+R**2*s)
        assert error<=2*s
        assert m==s*R**3
        assert R**16<=beta
        assert F(m,R**3)>=F(sb,R**4)
        ratios+=F(m,R**3)>F(sb,R**4)
        n+=1
    return n,ratios
if __name__=='__main__':
    print('Gaussian shifted Hessian comparisons and wrong coefficient violations',shifts())
    print('two-link quaternion updates and ignored-conjugation violations',walks())
    print('conjugated power schedules and strict improvements',scales())
