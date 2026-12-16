"""Finite exact checks for global Sobolev frame estimates."""
from fractions import Fraction as Q
from itertools import product

def adj(a):
    return tuple(zip(*a))


def add(a,b):
    return tuple(tuple(x+y for x,y in zip(r,s)) for r,s in zip(a,b))


def scale(a,k):
    return tuple(tuple(k*x for x in r) for r in a)


def mul(a,b):
    return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in adj(b)) for r in a)


def rot(k):
    c,s=Q(1-k*k,1+k*k),Q(2*k,1+k*k)
    return ((c,-s),(s,c))


def variance():
    count=fail=0
    I = rot(0)
    for p in ((1,1,1),(1,2,3),(1,7,31),(0,1,1)):
        weights = [Q(x,sum(p)) for x in p]
        for a,b,c in product(range(-3,4),repeat=3):
            frames = (rot(a), rot(b), rot(c))
            m=scale(I,0)
            for w,f in zip(weights,frames):
                m=add(m,scale(f,w))
            R=mul(m,adj(m))
            fail += R != I
            for w,f in zip(weights,frames):
                t=add(f,scale(m,-1))
                R=add(R,scale(mul(t,adj(t)),w))
            assert R==I
            count+=1
    return count,fail


def nerve():
    checks=0
    # Noncommutative signed permutation matrices in O(2).
    reflection=((1,0),(0,-1))
    frames=[mul(rot(i),reflection) if i%2 else rot(i) for i in range(-3,4)]
    for x,y,z in product(frames,repeat=3):
        cxy,cyz,cxz=mul(adj(x),y),mul(adj(y),z),mul(adj(x),z)
        assert mul(cxy,cyz)==cxz
        ty,tz=adj(cxy),mul(adj(cyz),adj(cxy))
        assert mul(y,ty)==x==mul(z,tz)
        checks+=1
    return checks


def angular():
    checked = 0
    for b in range(1,85):
        r0 = Q(1,2**b)
        total = 0
        for m in range(b+1):
            s=r0*2**m
            term = (Q(1,r0*r0)*(r0/s)**3)**2 * s**4
            assert term==(r0/s)**2
            total+=term
            checked+=1
        assert total < Q(4,3)
    return checked


def packing():
    # A marked cumulative count differs by at most one on every interval.
    weights=[Q((j*j+13*j+17)%31,31) for j in range(250)]
    cum=[Q(0)]
    for w in weights:
        cum.append(cum[-1]+w)
    count=0
    for i,a in enumerate(cum):
        for b in cum[i+1:]:
            assert abs((int(b)-int(a))-(b-a)) < 1
            count+=1
    return count


if __name__=="__main__":
    print("coisometries and failures of a single averaged square block:",*variance())
    print("noncommuting nerve paths:",nerve())
    print("angular shells and cumulative intervals:",angular(),packing())
