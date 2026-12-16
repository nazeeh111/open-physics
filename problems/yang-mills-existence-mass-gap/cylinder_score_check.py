"""Exact rational stationary chain and posterior covariance controls."""
from fractions import Fraction as Q
from itertools import product


def transpose(A):
    return list(zip(*A))


def matmul(A, B):
    return [[sum(x*y for x, y in zip(row, col)) for col in transpose(B)] for row in A]


def inverse(A):
    n = len(A)
    M = [list(v)+[Q(i == j) for j in range(n)] for i,v in enumerate(A)]
    for i in range(n):
        v = M[i][i]
        assert v > 0
        M[i] = [a/v for a in M[i]]
        for j in range(n):
            if i != j:
                M[j] = [a-M[j][i]*b for a,b in zip(M[j], M[i])]
    return [row[n:] for row in M]


def case(n, r):
    # Use unscaled incidence and observation noise of variance 1/beta.
    beta, d = r/(1-r*r), (1-r)/(1+r)
    raw = [[r**abs(i-j) for j in range(n+2)] for i in range(n+2)]
    M = [[Q(j in (i, i+1)) for j in range(n+2)] for i in range(n+1)]
    O = matmul(M, raw)
    S = matmul(O, transpose(M))
    for i in range(n+1):
        S[i][i] += 1/beta
    S_inv = inverse(S)
    regress = matmul(S_inv, O)
    for i,j in product(range(n+1), range(n+2)):
        assert regress[i][j] == beta*M[i][j]*(d if 1 <= j <= n else 1-r)
    B = [[raw[i+1][j+1]-d*(i == j) for j in range(n)] for i in range(n)]
    L = [row[1:n+1] for row in O]
    assert matmul(transpose(L), matmul(S_inv,L)) == B
    A = [row[1:n+1] for row in M]
    LtA = matmul(transpose(L), A)
    assert [[d*beta*x for x in row] for row in LtA] == B
    # Full score including both endpoints would give a different answer.
    T = matmul(transpose(L), M)
    assert T[0][0] != 0 and T[-1][-1] != 0
    Z = matmul(B,B)
    interior = matmul(LtA, transpose(LtA))
    assert [[x*beta*beta*d*d for x in row] for row in interior] == Z
    return n*n


if __name__ == "__main__":
    checks = sum(case(n,r) for n,r in product((2,3,5,7,10), (Q(1,4), Q(1,2), Q(3,4), Q(7,8))))
    print(checks, "interior matrix entries,", 20, "nonzero endpoint controls")
