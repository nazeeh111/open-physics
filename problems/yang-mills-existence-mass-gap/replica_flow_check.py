"""Exact linear surrogate for replica rotations, terminal gauges and divergence."""
from fractions import Fraction as Q
from itertools import product


def vecadd(a,b):
    return tuple(x+y for x,y in zip(a,b))


def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def project(x):
    r=[]
    for j in (0,2,4):
        c=Q(x[j]+2*x[j+1],5)
        r.extend((c,2*c))
    return tuple(r)


def rotate(x,sign,half=False):
    if sign<0:
        z=x[-2:]+x[:-2]
    else:
        z=x[2:]+x[:2]
    if not half:
        return z
    y=x[2:]+x[:2] if sign<0 else x[-2:]+x[:-2]
    return tuple(Q(2*a+2*b-c,3) for a,b,c in zip(x,z,y))


def R(x,sign,half=False):
    return vecadd(sub(x,project(x)),rotate(project(x),sign,half))


def test():
    good=broken=skew=0
    for x in product((-1,0,1),repeat=6):
        z=tuple(j%3-u for j,u in enumerate(x))
        for sign in (-1,1):
            y=R(x,sign,True)
            assert dot(y,y)==dot(x,x)
            assert R(y,sign,True)==R(x,sign)
            assert R(R(x,sign),-sign)==x
            correction=sub(R(x,sign),rotate(x,sign))
            assert project(correction)==(0,)*6
            final=vecadd(rotate(z,sign),correction)
            rhs=vecadd(rotate(sub(z,x),sign),sub(R(x,sign),y))
            assert sub(final,y)==rhs
            broken+=sub(rotate(z,sign),y)!=rhs
            good+=1
        # Diagonal cutoff times a skew generator times the same cutoff.
        diag=tuple(Q(1+x[j]**2,3) for j in range(6))
        u=tuple(s*a for s,a in zip(diag,x))
        v=sub(rotate(project(u),1),rotate(project(u),-1))
        dx=tuple(s*a for s,a in zip(diag,v))
        assert dot(dx,x)==0
        skew+=1
    assert broken>0
    return good,broken,skew


if __name__=="__main__":
    print("linear checks, omitted corrections detected, skew controls:",*test())
