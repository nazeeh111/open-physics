"""Integer second-order pure gauges, rational scaling and long-line check."""
from itertools import product
from fractions import Fraction as Q

def add(a,b):
    return tuple(i+j for i,j in zip(a,b))
def neg(a):
    return tuple(-i for i in a)
def mul(a,b):
    w,x,y,z=a
    t,u,v,r=b
    return (w*t-x*u-y*v-z*r,w*u+x*t+y*r-z*v,w*v-x*r+y*t+z*u,w*r+x*v-y*u+z*t)
def sub(a,b):
    return add(a,neg(b))
def twice_x2(a,b,sign):
    c=sub(a,b)
    return c,add(mul(c,c),tuple(sign*x for x in sub(mul(a,b),mul(b,a))))
def path(points,sign):
    z=(0,0,0,0)
    x,y=z,z
    for a,b in zip(points,points[1:]+points[:1]):
        c,d=twice_x2(a,b,sign)
        y=add(y,add(d,add(mul(x,c),mul(x,c))))
        x=add(x,c)
    assert x==z
    return y
def trial():
    data=[(0,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(0,1,2,3),(0,2,-3,1)]
    n=0
    stale=0
    for p in product(data,repeat=4):
        assert not any(path(p,-1))
        stale+=any(path(p,1))
        n+=1
    return n,stale
def scales():
    n=0
    for j in range(1,89):
        r=Q(1,4**j)
        for R in (1,2,j,2**j,2**(j+9),4**(2*j)):
            L=1+Q(2*j,R)
            target=r*r+Q(1,8**j*R)
            a=r*2*j
            assert a**3+a*a/R <= 128*target
            for m in (2,3,4,6):
                sigma=r**m
                s0=sigma/r
                errors=(s0*s0*L**2,(s0*s0*L)**3/sigma**2,(s0*s0*L)**2*r**8/sigma**2)
                assert max(errors)<=128*target
                n+=1
    return n
def long_line():
    n=0
    for j in range(1,30):
        H=2**j
        # For k<=R/2, 2 sin(pi k/R)<=8 k/R.
        # Harmonic series through 2^u exceeds u/2.
        u=H**3
        assert Q(u,16*H**2)==Q(H,16)
        n+=1
    return n
if __name__=='__main__':
    print('quadratic plaquette cancellations and wrong-sign failures',trial())
    print('rational Jacobian and cutoff schedules',scales())
    print('uncut long-line divergence examples',long_line())
