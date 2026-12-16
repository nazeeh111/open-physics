"""Independent interpolation identity checks and sharp nonabelian obstructions."""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import pi, sin
from cmath import exp


def tr(x):
    return tuple(tuple(v) for v in zip(*x))


def mult(x,y):
    return tuple(tuple(sum(a*b for a,b in zip(u,v)) for v in tr(y)) for u in x)


def combine(*pairs):
    return tuple(tuple(sum(c*m[i][j] for c,m in pairs) for j in range(3)) for i in range(3))


def diff(x,y):
    return combine((1,x),(-1,y))


def rotate(axis, a):
    c,s = (1-a*a)/(1+a*a), 2*a/(1+a*a)
    p = [[int(i==j) for i in range(3)] for j in range(3)]
    u,v = (axis+1)%3,(axis+2)%3
    p[u][u]=p[v][v]=c
    p[u][v]=-s
    p[v][u]=s
    return tuple(map(tuple,p))


def check_transport():
    rng = Random(414)
    eye=rotate(0,F(0))
    successes = errors = 0
    for trial in range(12):
        w = (F(1,6),F(1,3),F(1,2))
        entries = {}
        for i,j in product(range(3),repeat=2):
            if i==j:
                entries[i,j]=eye
            if i<j:
                a=F(rng.randrange(1,8),10**(trial+3))
                entries[i,j] = rotate((i+j)%3,a)
                entries[j,i] = tr(entries[i,j])
                assert mult(entries[i,j],entries[j,i]) == eye
        def D(i,j,k):
            return diff(mult(entries[i,j],entries[j,k]),entries[i,k])
        b = {(i,j):combine(*[(w[l],mult(entries[i,l],entries[l,j]))
                              for l in range(3)]) for i,j in product(range(3),repeat=2)}
        for i,j,k in product(range(3),repeat=3):
            lhs = diff(mult(b[i,j],b[j,k]),b[i,k])
            leading = mult(diff(b[i,j],entries[i,j]),diff(b[j,k],entries[j,k]))
            right = diff(leading,combine(*[(w[l],mult(D(i,l,j),D(j,l,k))) for l in range(3)]))
            wrong = diff(leading,combine(*[(w[l],mult(D(i,l,j),D(l,j,k))) for l in range(3)]))
            assert lhs == right
            successes += 1
            errors += lhs != wrong
    assert errors > 0
    print(f"SO(3) transport identity passed {successes} times. Swapped indices failed {errors} times.")


def sharp():
    for m in range(8, 265):
        # X=i sigma_1 of unit norm, A_1=pi X/m.
        # The adjoint action on span(i sigma_2, i sigma_3) is planar.
        z = exp(2j*pi/m)
        u = [z**(-x) for x in range(m)]
        assert abs(sum(u)) < 1e-10
        assert max(abs(u[x] - z*u[(x+1)%m]) for x in range(m))<1e-10
        # A half turn does not give a zero-mean field.
        assert abs(sum(exp(-1j*pi*x/m) for x in range(m)))>m/2
        for a, sign in [(1/m,-1),(1/(4*m),1)]:
            # w=2(sin^2 a-sin^2 z)^2 for perpendicular Pauli directions.
            val = 2/m**2 - 8*sin(a)**2
            assert sign*val > 0
    print("257 adjoint cycles and 514 explicit SU(2) curvature signs passed")


if __name__ == "__main__":
    check_transport()
    sharp()
