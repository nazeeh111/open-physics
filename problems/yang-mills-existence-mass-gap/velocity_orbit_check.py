"""Adjoint partial Fourier commutator tests using quaternion structure constants."""
from itertools import product


def eps(a,b,c):
    if len({a,b,c}) < 3:
        return 0
    return 1 if (a,b,c) in ((0,1,2),(1,2,0),(2,0,1)) else -1


def C(p):
    return [[sum(2*eps(a,d,b)*p[d] for d in range(3)) for b in range(3)] for a in range(3)]


def check():
    count = wrong = magnetic = 0
    for a,b,c in product(range(3),repeat=3):
        x = -2*eps(a,b,c)+2*eps(a,c,b)
        assert x == -4*eps(b,c,a)
        assert eps(a,a,c) == 0
        count += 1
        wrong += x != -x
    H = ((1,3,4),(3,-1,5),(4,5,7))
    for v in product(range(-4,5),repeat=3):
        A = C(v)
        assert sum(A[i][j]*H[i][j] for i,j in product(range(3),repeat=2)) == 0
        m = max(abs(t) for row in A for t in row)
        assert 3*m*m >= 4*sum(t*t for t in v)
        magnetic += 1
    print("brackets, wrong nonzero signs, magnetic bounds:", count,wrong,magnetic)


if __name__ == "__main__":
    check()
