"""Finite exact controls for the sheared-cover comparison."""
from fractions import Fraction as Q
from itertools import product
from math import lcm
from random import Random


def matmul(A,B):
    bt = list(zip(*B))
    return [[sum(x*y for x,y in zip(a,b)) for b in bt] for a in A]


def trace(G):
    return sum(row[i] for i,row in enumerate(G))


def cycle():
    """Choose D rational and B such that A * B (entrywise) is D squared."""
    rng = Random(12893711)
    n = strict = no_loss_false = 0
    for nx,ny in [(2,2),(2,3),(3,4),(4,5),(7,5)]:
        for example in range(22):
            D = [[rng.randint(1,9) for j in range(ny)] for i in range(nx)]
            A = D if not example else [[rng.randint(1,9) for j in range(ny)] for i in range(nx)]
            B = [[Q(d*d,a) for d,a in zip(row,arow)] for row,arow in zip(D,A)]
            K = matmul(A,list(zip(*B)))
            J = matmul(D,list(zip(*D)))
            Z = trace(K)
            assert Z == trace(J)
            L,M = K,J
            for k in range(1,9):
                assert trace(L) >= trace(M)
                # Test the two constant unit vectors, normalized by sqrt(nx),sqrt(ny).
                assert trace(M) * (nx*ny)**k >= sum(map(sum,D))**(2*k)
                if not example:
                    assert trace(L) == trace(M)
                strict += trace(L) > trace(M)
                no_loss_false += trace(L) < Z**k
                L,M = matmul(L,K),matmul(M,J)
                n += 1
    assert strict and no_loss_false
    return n,strict,no_loss_false


def reverse():
    A = [[2,3,7],[4,2,1]]
    B = [[5,8,2],[9,1,3]]
    n = wrong = 0
    for k in range(1,6):
        for c in product(list(product(range(2),range(3))),repeat=k):
            ordinary = inv = rev = bad = 1
            for i in range(k):
                x,y = c[i]
                z = c[(i+1)%k][0]
                ordinary *= A[x][y]*B[z][y]
                inv *= B[x][y]*A[z][y]
                rev *= A[c[-i][0]][c[-i-1][1]] * B[c[-i-1][0]][c[-i-1][1]]
                bad *= A[c[-i][0]][c[-i][1]] * B[c[-i-1][0]][c[-i][1]]
            assert inv == rev
            assert 4*ordinary*inv <= (ordinary+inv)**2
            wrong += inv != bad
            n += 1
    return n,wrong


def areas():
    n = large = partial = 0
    for Qr in (3,9,15,45,105):
        for r in range(1,Qr):
            for sign in (1,-1):
                for m in (8,12,28):
                    x = sign * Q(r,Qr)
                    t = m+x
                    s = m*13
                    L0 = s*(t+x)/t
                    k = lcm((s/t).denominator,(L0/abs(x)).denominator)
                    assert (s*k/t).denominator == (L0*k/abs(x)).denominator == 1
                    assert k*s/t*x + k*s == k*L0
                    assert k*s*(t+x) == t*k*L0
                    # The second swap works at grid nodes of either sign.
                    node = Q(2,3)
                    assert (node*abs(x))*(k*L0/abs(x)) == node*k*L0
                    assert (node*abs(x))*k*L0 == abs(x)*node*k*L0
                    partial += (s/t).denominator < k
                    large += k*L0 > 4*s
                    n += 1
    assert partial
    return n,partial,large


def gauge():
    """Two-dimensional order-two Wilson transfer on holonomies at two cuts.

    A n-plaquette strip has convolution weights 1 plus/minus tau^n.
    Haar measure on holonomy gives a factor 1/2 at each cut.
    """
    n = strict = 0
    for t in (Q(1,3),Q(1,2),Q(7,8)):
        for a,b in product(range(1,10),repeat=2):
            W = lambda k: [[(1+(-1)**(i+j)*t**k)/2 for j in range(2)] for i in range(2)]
            K = matmul(W(a),W(b))
            L = K
            for k in range(1,9):
                assert trace(L) == 1 + t**(k*(a+b))
                strict += trace(L) < trace(K)**k
                L = matmul(L,K)
                n += 1
    return n,strict


if __name__ == "__main__":
    print("matrix comparisons, strict, failure of zero-cost claim",*cycle())
    print("cycle reversals, wrong reflection caught",*reverse())
    print("areas, second divisibility needed, large covers",*areas())
    print("binary Wilson transfer, strict loss",*gauge())
