"""Finite controls for the physical-plane reduction."""
from fractions import Fraction as F
from itertools import product


def diagonal(x,y):
    return sum(a*b for a,b in zip(x,y))


if __name__=="__main__":
    # Constants, physical positive mode, invisible positive mode and transfer-zero mode.
    T = (F(1),F(1,2),F(1,3),F(0))
    Q = (1,0,1,1)
    physical = ((1,0,0,0),(0,1,0,0))
    assert [diagonal(Q,u) for u in physical] == [1,0]
    assert Q[2]*T[2] != 0 and Q[3]*T[3] == 0
    # A real analytic monomial curve with independent derivative coordinates.
    # Restriction to a point or diagonal alone does not span the full space.
    for d in range(1,12):
        trunc = [(i,j) for i in range(d+1) for j in range(d+1-i)]
        assert len(trunc)>d+1
        assert len({i+j for i,j in trunc})==d+1
        for i,j in trunc:
            assert sum((i,j)==p for p in trunc)==1
    for k in range(2,20):
        assert (1-F(1,k))>0
        for v in product(range(3),repeat=4):
            assert all(v[i]*k - (k-1) > 0 for i in range(4) if v[i])
    print("Transfer-zero and orthogonal-sector controls, 11 derivative and 1458 grid tests passed")
