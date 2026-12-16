"""Exact controls for the adjoint-pair and density-tilt argument."""
from fractions import Fraction as Q
from itertools import permutations, product


def cross(a,b):
    return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3]
                 for i in range(3))


def minus(a,b,c=1):
    return tuple(x-c*y for x,y in zip(a,b))


def rotate(axis,x):
    # Rotation of angle with cosine 3/5 and sine 4/5, in SO(3).
    e = tuple(int(i==axis) for i in range(3))
    w = cross(e,x)
    return tuple(Q(3*x[i]+2*e[i]*x[axis]+4*w[i],5) for i in range(3))


def bracket():
    count = 0
    for d in (1,2,9,53):
        t = Q(1,d)
        for axis in range(3):
            R = lambda x: rotate(axis,x)
            for u in permutations((1,2,3)):
                y = tuple(d*v for v in minus(u,R(u)))
                for v in permutations((-3,2,7)):
                    z = tuple(d*w for w in minus(v,R(v)))
                    expected = tuple(d*w for w in minus(cross(u,v),R(cross(u,v))))
                    a,b,c = cross(y,v),cross(u,z),cross(y,z)
                    assert expected == tuple(x+y0-t*z0 for x,y0,z0 in zip(a,b,c))
                    assert expected != tuple(x+y0+t*z0 for x,y0,z0 in zip(a,b,c))
                    count+=1
    print(count,"rotated graph brackets with a reversed-sign control")


def necessity():
    # f(R)=axial(R-R^T) is annihilated by I-Ad(R).
    basis = [tuple(int(i==j) for i in range(3)) for j in range(3)]
    for axis in range(3):
        R = [rotate(axis,e) for e in basis]
        f = tuple(R[(i+1)%3][(i+2)%3]-R[(i+2)%3][(i+1)%3] for i in range(3))
        assert f[axis] and f==rotate(axis,f)
        assert f!=rotate((axis+1)%3,f)
    print("three singular one-action directions detected")


def tilt():
    # On the circle let v=1+a cosθ, positive density proportional to v².
    # For V=-2 log v the claimed correction is -v''/v.
    from math import comb
    def integ(p):
        return sum(Q(comb(i,i//2),2**i)*x for i,x in enumerate(p) if i%2==0)
    def mul(p,q):
        out = [Q(0)]*(len(p)+len(q)-1)
        for i,x in enumerate(p):
            for j,y in enumerate(q):
                out[i+j] += x*y
        return out
    def diff(p):
        return [i*x for i,x in enumerate(p) if i]
    def sq(p):
        return mul(p,p)
    sine2 = [1,0,-1]
    cases = 0
    for a,b,d in product((Q(1,5),Q(-1,2),Q(99,100)),(-3,0,4),range(1,10)):
        v = [1,a]
        X = [comb(d,i)*b**i for i in range(d+1)]
        lhs = integ(mul(sine2,sq(diff(mul(v,X)))))
        main = integ(mul(sine2,mul(sq(v),sq(diff(X)))))
        rhs = main+a*integ([0]+mul(v,sq(X)))
        assert lhs==rhs
        wrong = rhs+2*a*a*integ(mul(sine2,sq(X)))
        assert wrong>lhs
        cases+=1
    print(cases,"weighted derivative tests with the wrong potential sign")


if __name__=="__main__":
    bracket()
    necessity()
    tilt()
