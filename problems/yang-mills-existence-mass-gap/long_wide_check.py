"""Finite range checks for the arbitrary-period extension, standard library only."""
from fractions import Fraction as Q
from math import isqrt
from itertools import product

def schedules():
    n = empty = unrepaired = 0
    for k in range(12, 54):
        for beta in (2**k - 1, 2**k, 2**k + 1):
            for R in sorted({1, 2, 3, max(1,isqrt(beta)//64), isqrt(beta)//64+1,
                             5*isqrt(beta), beta, beta**6, 10**240}):
                W = isqrt(beta * R**2)
                w = min(W, beta//64)
                q = 1 << (isqrt(beta*w).bit_length()-1)
                assert 4*w <= q <= beta//8
                assert beta*w <= 4*q*q
                assert Q(beta*beta*R*w, q**3)**4 >= beta*R**2
                skips = (1 << w.bit_length()) <= W
                if skips:
                    assert Q(32,w) <= Q(4096,beta)
                else:
                    empty += 1
                unrepaired += 2*isqrt(beta*W) >= beta
                n += 1
    assert empty and unrepaired
    return n, empty, unrepaired

def covers():
    n = miss = double = 0
    for W in range(8,18):
        middle = sum(1 << j for j in range((W+3)//4, 3*W//4 + 1))
        for w in range(8,W+1):
            m = (W+w-1)//w
            starts = [k*w for k in range(m-1)] + [W-w]
            windows = [((1 << (w+1))-1) << a for a in starts]
            assert sum(x.bit_count() for x in windows) >= W+1
            assert all(any(x & 1 << j for x in windows) for j in range(W+1))
            for S in range(1 << ((3*W)//4 - (W+3)//4 + 1)):
                if 2*S.bit_count() <= middle.bit_count():
                    continue
                bad = S << ((W+3)//4)
                counts = [(x & bad).bit_count() for x in windows]
                b = sum(32*c >= w for c in counts)
                assert 8*bad.bit_count() >= W
                assert 32*bad.bit_count() <= m*w+64*w*b
                assert 64*b >= m
                double += sum(counts)>bad.bit_count()
                n += 1
    for W,w in product(range(32,340),range(8,32)):
        m = (W+w-1)//w
        starts = [k*w for k in range(m-1)] + [W-w]
        assert starts[-1]+w == W
        miss += ((W//w)*w)<W
    return n,double,miss

if __name__=="__main__":
    print("scale ranges, no omissions, uncapped failure",*schedules())
    print("bad patterns, active overlaps, lost end if last interval omitted",*covers())
