"""A rotation where two estimates of the mixed contribution both lose too much."""
from fractions import Fraction as F


def tr(A):
    return sum(row[i] for i,row in enumerate(A))


def mul(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    c,b = F(35,37),F(12,37)
    U = [[1,0,0,0],[0,c,-b,0],[0,b,c,0],[0,0,0,1]]
    T = list(zip(*U))
    I = [[int(i==j) for j in range(4)] for i in range(4)]
    assert mul(T,U) == I
    R = mul(T,[U[i] for i in (0,2,1,3)])
    G = [[R[j//2*2+i%2][i//2*2+j%2] for j in range(4)] for i in range(4)]
    z,t = 2*b*c,c*c-b*b
    assert z == F(840,1369) and 0 < t < 1
    assert G == [[1,0,0,t],[0,z,0,0],[0,0,-z,0],[t,0,0,1]]
    # X=I/sqrt(2). The eigenvalues of G are 1+t, 1-t, z, -z.
    A = ((1+t)+(1-t)+z+z)/2
    E = F(tr(mul(R,R)),2)
    r = F(tr(mul(R,G)),2)
    v = sum((U[i][j]+U[i+2][j+2])**2 for i in range(2) for j in range(2))/8
    assert (r,v,A,E) == (1+z*z,F(1296,1369),1+z,2)
    assert r < A < E

    def cubic(s):
        u = s+4
        return u**3-14*u**2+47*u-26

    lo,hi = F("5.19704249"),F("5.19704250")
    assert 5 < lo < hi < 6 and cubic(lo) < 0 < cubic(hi)
    # The cubic is increasing for u>=9. Both excesses decrease with s.
    assert A + 16*v/(hi-1)-hi > F("0.025")
    assert r + 16*v/(lo-1)-lo < -F("0.211")
    print("v, r, trace norm, energy",v,r,A,E)
    print("Both estimates overshoot by > 0.025. The actual excess is < -0.211.")


if __name__ == "__main__":
    check()
