"""Standard-library checks for the staggered spacing threshold in README.md."""
from fractions import Fraction as R
from itertools import combinations,product
from math import isqrt,lcm

def polynomial(x):
    return 4*x**4+16*x**3+20*x*x-24*x-7

def isolate():
    lo,hi=R(6,7),R(7,8)
    assert polynomial(lo)<0<polynomial(hi)
    for _ in range(110):
        mid=(lo+hi)/2
        if polynomial(mid)>0:hi=mid
        else:lo=mid
    assert polynomial(lo)<0<polynomial(hi) and lo*lo>R(3,4)
    return lo,hi

def distance2(t):
    return 3-2*t-t*t/2

def rational_sites(p,u):
    """A rational point on the unit circle with half-angle tangent u."""
    a=(1-u*u)/(1+u*u)
    c=2*u/(1+u*u)
    assert a*a+c*c==1 and a>c>0
    s=(-1)**(p[0]+p[1])
    directions=((R(0),a,s*c),(a,R(0),-s*c),(R(0),R(1),R(0)))
    O=tuple(R(1+2*i) for i in p)
    points=[tuple(x-1 for x in O),O]
    for i,v in enumerate(directions):
        for sign in (1,-1):
            points.append(tuple(O[k]-int(i==k)+sign*v[k]/2 for k in range(3)))
    return points

def verify():
    lo,hi=isolate()
    Q=10**16
    dl=isqrt(int(distance2(hi)*Q**2))
    dh=isqrt(int(distance2(lo)*Q**2))+1
    assert dh-dl==1
    def decimal(i):return f'{i//Q}.{i%Q:016d}'
    print('threshold strictly between',decimal(dl),'and',decimal(dh))
    # Floor of the half-angle tangent, independently on each endpoint.
    u0=isqrt(int((1-hi)/(1+hi)*Q**2))
    u1=isqrt(int((1-lo)/(1+lo)*Q**2))
    assert u0==u1
    u=R(u0,Q)
    print('rational example uses u =',decimal(u0))
    points=[q for p in product((0,1),(0,1),(0,)) for q in rational_sites(p,u)]
    assert len(points)==32
    scale=lcm(*(v.denominator for q in points for v in q))
    P=[tuple(int(v*scale) for v in q) for q in points]
    def delta(x,y,L):
        return (x-y+L*scale//2)%(L*scale)-L*scale//2
    best=16*scale**2
    tests=0
    for i,j in combinations(range(len(P)),2):
        D=sum(delta(x,y,L)**2 for x,y,L in zip(P[i],P[j],(4,4,2)))
        best=min(best,D)
        tests+=1
    assert tests==496
    d2=R(best,scale**2)
    assert (R(dl,Q)-R(2,Q))**2<d2<distance2(lo)
    print(tests,'pairs in 4 x 4 x 2 cover, nearest distance exceeds',decimal(dl-2))
    return u

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Verification requires assertions. Disable Python optimization.')
    verify()
