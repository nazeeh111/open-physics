"""Rational Lie-color controls for the normal maps with fixed endpoints."""
from fractions import Fraction as F
from random import Random
from itertools import product

rng=Random(62831853)
E = [tuple(int(i==j) for j in range(3)) for i in range(3)]
Z=(0,0,0)


def color():
    return tuple(rng.randint(-8,8) for _ in range(3))


def add(a,b):
    return tuple(x+y for x,y in zip(a,b))


def scale(t,a):
    return tuple(t*x for x in a)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def cross(a,b):
    return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))


def matrix(a):
    return [[cross(a,c)[i] for c in E] for i in range(3)]


def matmul(a,b):
    return [[dot(x,y) for y in zip(*b)] for x in a]


def trace(a):
    return sum(row[j] for j,row in enumerate(a))


def dc(z,i,d):
    return sum_vec(
        scale(sign_i*sign_j, cross(d, z[j]) if i<j else cross(z[j],d))
        for j in range(4) if j!=i
        for sign_i in [1 if i<2 else -1]
        for sign_j in [1 if j<2 else -1])


def sum_vec(g):
    x=Z
    for y in g:
        x=add(x,y)
    return x


def B(z,w):
    return scale(F(1,2),sum_vec(dc(z,i,w[i]) for i in range(4)))


def D(z):
    return sum_vec(scale(1 if i<2 else -1,z[i]) for i in range(4))


def S(z):
    return dot(D(z),B(z,z))


def main():
    wrong, single, terms, valid, loss, zero = [0]*6
    for _ in range(90):
        z=[color() for _ in range(4)]
        u=[color() for _ in range(4)]
        zp=[add(x,y) for x,y in zip(z,u)]
        zm=[add(x,scale(-1,y)) for x,y in zip(z,u)]
        assert B(zp,zm)==add(B(z,z),scale(-1,B(u,u)))
        v=dot(D(zm),B(z,z))
        d=dot(B(zp,zm),D(u))
        assert S(z)-S(u)==v+d
        wrong += d!=0
        single += dot(B(z,zm),D(u))!=d
        for i in range(4):
            dC=[[dc(z,i,b)[j] for b in E] for j in range(3)]
            assert trace(dC)==0
            bad=matmul(matrix(color()),dC)
            loss+=trace(bad)!=0
            terms+=1
            for j in range(4):
                # T(d,e) = <B(d at i,e at j),Du>, all mixed
                # second correction diagonal color traces must vanish.
                ts=[]
                for b in E:
                    a=[Z]*4
                    a[i]=b
                    ts.append(dot(dc(a,j,b),D(u)))
                assert sum(ts)==0
                valid+=1
                if i!=j:
                    zero+=int(any(dot(dc(a,j,e),D(u)) for e in E))
    assert wrong and single and loss and zero
    print("quadratic derivative traces",terms,"adjoint bracket traces",valid)
    print("omitted correction failures",wrong,"half polarization failures",single)
    print("color-mixing failures",loss,"nontrivial mixed blocks",zero)


if __name__=="__main__":
    main()
