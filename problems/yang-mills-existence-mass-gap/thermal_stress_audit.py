"""Exact finite controls on the thermal mark-pair argument.

Each binary vector labels a linear statistic of independent fair GF(2) bits.
Entropy is computed in bits as rank, including deterministic dependencies.
"""
from fractions import Fraction as F
from random import Random


def H(A):
    piv = {}
    for x in A:
        while x:
            k = x.bit_length()
            if k not in piv:
                piv[k] = x
                break
            x ^= piv[k]
    return len(piv)


def I(A, B, R=()):
    return H(A+R)+H(B+R)-H(R)-H(A+B+R)


def chain(A,B,T,R):
    assert set(T) <= set(R)
    P = 0
    P0 = 0
    for i in range(len(A)):
        C = R+A[:i]+B[:i]
        P += I(A[i:i+1],B[i:i+1],C)
        P0 += I(A[i:i+1],C,T)+I(B[i:i+1],C,T)
    total = sum(H((x,)+T)-H(T) for x in A+B)
    assert P <= I(A,B,R)
    assert P+P0 == total-H(A+B+R)+H(R)
    assert P+P0 == total-H(A)-H(B)+I(A,R)+I(B,R)+I(A,B,R)
    return P


if __name__ == "__main__":
    rng = Random(91593)
    for _ in range(1000):
        k = rng.randrange(2,9)
        l = rng.randrange(1,10)
        z = tuple(rng.randrange(2**k) for _ in range(2*l+4))
        chain(z[:l],z[l:2*l],z[-1:],z[-4:])
    repeated = (1,)*8
    assert chain(repeated,repeated,(),()) == 1
    assert sum(I((x,),(x,)) for x in repeated) == 8
    for p in range(4,204,2):
        theta = F(1,2)-F(1,p)
        exponent = F(4,1)/(2*theta)
        assert -4 - exponent*2*theta == -8
        assert 3+exponent == 7 + F(8,p-2)
    print("1000 binary chain tests, 8-vs-1 synergy control, 100 moment exponents passed")
