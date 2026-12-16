"""Dimension-four dyadic separation and transport controls for a connection."""
from fractions import Fraction as Q
from math import sin, cos, sqrt, pi
from random import Random
from itertools import product


def qmul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g+c*e+d*f-b*h, a*h+d*e+b*g-c*f)


def point(dx,dy):
    return qmul((cos(dx),sin(dx),0,0),(cos(dy),0,sin(dy),0))


def ball():
    # Rectangle in a trivial bundle with constant connection i dx+j dy.
    # Curvature [i,j]=2k. The exact transport commutator chord is
    # 2|sin(width) sin(height)|, bounded by twice the area.
    count=wrong=0
    for i,j in product(range(1,18),repeat=2):
        a=i/13.
        b=j/27.
        c=qmul(point(a,b),point(-a,-b))
        d=sqrt((1.-c[0])**2+sum(x*x for x in c[1:]))
        assert abs(d-2*abs(sin(a)*sin(b))) < 1e-12
        assert d <= 2*a*b+1e-12
        wrong += int(d > a*b+1e-12)
        count+=1
    assert wrong
    print(count,"area bounds,", wrong,"violations of omitting bracket factor")


def dyadic():
    # Test separation on a periodic line, which lower bounds separation
    # of centers of distinct dyadic scales in the four-dimensional grid.
    rng=Random(61)
    checked=0
    duplicate=0
    for H in (16,19,57,101,128,2031,16013):
        for _ in range(24):
            x=rng.randrange(H)
            last=rng.randrange(3,H.bit_length())
            data=[]
            for j in range(3,last+1):
                r=Q(H,2**j)
                # Include every interval whose closure meets [x,x+1].
                for i in range(int(x/r)-1,int((x+1)/r)+1):
                    if r*i<=x+1 and r*(i+1)>=x:
                        y=r*(Q(1,2)+i)%H
                        dx=abs(y-x)
                        data.append((r,y,min(dx,H-dx)))
            for i,(r,y,dy) in enumerate(data):
                for s,z,dz in data[:i]:
                    dist=min(abs(y-z),H-abs(y-z))
                    assert dist>=min(r,s)/2
                    checked+=1
            a=min(r for r,y,dy in data)
            rest=sorted(dy for r,y,dy in data)[1:]
            if rest:
                assert rest[0]>=a/4
                assert sum(1/d for d in rest)<=60/a
            duplicate += int(len(rest)>0)
    print(checked,"dyadic separations,",duplicate,"nontrivial second-center tests")


if __name__ == "__main__":
    ball()
    dyadic()
