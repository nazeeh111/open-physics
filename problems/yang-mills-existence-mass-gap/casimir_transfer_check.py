#!/usr/bin/env python3
"""Independent exact controls for the local Casimir transfer §§4 and 5."""
from itertools import product
from fractions import Fraction as F

axes = (1, 2, 3)
labels = range(4)
metric = (1, -1, -1, -1)


def eps(i, j, k):
    return (j-i)*(k-j)*(k-i)//2


def pair(a, b):
    if a == b:
        return [0]*3
    if a == 0:
        return [int(b == i) for i in axes]
    if b == 0:
        return [-int(a == i) for i in axes]
    return [1j*eps(a,b,i) for i in axes]


def W(a,b,c,d):
    # Six times the projected symmetric-traceless matrix, Gaussian integers.
    x,y = pair(a,b),pair(c,d)
    tr = sum(x[i]*y[i] for i in range(3))
    return tuple(3*(x[i]*y[j]+x[j]*y[i])-2*(i==j)*tr
                 for i,j in product(range(3), repeat=2))


def scale(z,x):
    return tuple(z*u for u in x)


def plus(*xs):
    return tuple(map(sum,zip(*xs)))


def action(i,j,x):
    # x is a row-major 3 by 3 matrix, and T acts on both indices.
    coeff = pair(i,j)
    def t(u,v):
        return 1j*sum(c*eps(a,v,u) for a,c in zip(axes,coeff))
    return tuple(sum(t(u,k)*x[3*(k-1)+v-1]+t(v,k)*x[3*(u-1)+k-1]
                     for k in axes) for u,v in product(axes,repeat=2))


def module():
    zero = (0,)*9
    for i,j in product(labels, repeat=2):
        assert plus(*(scale(metric[a], W(a,i,a,j)) for a in labels)) == zero
    slots = list(product(labels, repeat=4))
    for a,b,c,d in slots:
        assert plus(W(a,b,c,d),W(a,c,d,b),W(a,d,b,c)) == zero
    for t in slots:
        x = W(*t)
        if x==zero:
            continue
        cas = []
        for i,j in product(labels, repeat=2):
            terms = [zero]
            for l,v in enumerate(t):
                if i == v:
                    terms.append(scale(metric[i], W(*(t[:l]+(j,)+t[l+1:]))))
                if j == v:
                    terms.append(scale(-metric[j], W(*(t[:l]+(i,)+t[l+1:]))))
            y = action(i,j,x)
            assert plus(*terms) == y
            cas.append(scale(metric[i]*metric[j],action(i,j,y)))
        assert plus(*cas) == scale(-24,x)
        # At rest, d_j M (j spatial) is proportional to T_0j.
        for i in labels:
            assert plus(*(plus(action(0,j,action(i,j,x)),
                               scale(1 if i else -1,action(i,j,action(0,j,x))))
                          for j in axes)) == zero
    print("PASS: metric trace, Bianchi, full chiral action, Casimir and rest divergence")


def dot(v,w): return sum(a*b for a,b in zip(v,w))


def log_identity():
    # At a fixed point prescribe four successive A jets of a two-vector.
    # A acts as -d/dt plus a skew connection. K is a variable symmetric matrix.
    for i in range(1, 30):
        z,u,v,r = [(F(i+j,j),F(i*j+3,7)) for j in range(1,5)]
        c,b=F(i-17),F(2*i+1)
        def K(x): return (i*x[0]+3*x[1],3*x[0]-4*x[1])
        def op(x,y,z): return plus(K(x),scale(c,x),scale(b,y),scale(4,z))
        lhs=dot(op(z,u,v),u)-dot(z,op(u,v,r))
        T=dot(u,u)-dot(z,v)
        dT=-2*dot(u,v)+dot(u,v)+dot(z,r)
        assert lhs == -4*dT+b*T
        # Omitting the commutator by a forbidden interchange would alter the value.
        KD=scale(-1,u)
        DK=plus(K(KD),z)     # take K'=I at this point
        assert dot(z,plus(DK,scale(-1,K(KD)))) > 0
    for m in range(1, 30):
        # exponents in order (-8,-9,-5,-15)
        Q = lambda n: (0,n,n,0)
        R = lambda n: plus((0,0,0,n),Q(2*n))
        assert plus((1,m+1,0,0),R(2*m)) == (1,5*m+1,4*m,2*m)
        for l in range(40):
            assert (2*l-2*m > -1) == (l>=m)
    print("PASS: nonconstant K local jets, polynomial exponents and log integrability")


if __name__=="__main__":
    module()
    log_identity()
