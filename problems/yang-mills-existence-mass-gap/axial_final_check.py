"""Mixed-circumference axial support, adjoint continuation and common lift controls."""
from fractions import Fraction as Q
from itertools import product
from random import Random


def tr(A):
    return [list(c) for c in zip(*A)]


def mul(A, B):
    return [[sum(a*b for a, b in zip(r, c)) for c in tr(B)] for r in A]


def sub(A, B):
    return [[x-y for x, y in zip(r, s)] for r, s in zip(A, B)]


def join(A, B):
    return [r + s for r, s in zip(A, B)]


def checks():
    geo = gram = shifted = common = marginal_only = 0
    for Y, X, d, endpoint, cut in product(
        range(4, 17, 4), range(4, 37, 4), (Q(1, 4), Q(1), Q(3, 2)),
        (Q(1, 8), Q(1, 6)), (Q(1, 2), Q(3, 4))
    ):
        if Y > X or 2*d >= Y:
            continue
        Delta = X - Y
        delta = endpoint*d
        eta = d/4
        w = X-2*delta
        h = cut*eta
        assert w-Delta > 4*eta
        assert 2*(w-h)-2*Delta > 6*eta
        for t in (Q(0), d/512):
            H = d, X-d
            Hp = 2*delta - H[1]+2*w, 2*delta - H[0]+2*w
            assert H[1]+eta < Hp[0] and Hp[1]+eta < H[0]+2*w
            V = w+delta-H[1], w+delta-H[0]
            Vp = H[0]-delta, H[1]-delta
            for left, right in (V,Vp):
                assert left > eta and right < w-eta and right-left > Delta
                assert 2*w-h-right > right+eta
            assert w+delta-t > delta+t+eta
            if not t:
                # Dropping the twist gives identical layers.
                assert delta-t == delta+t
            geo += 1
    rng = Random(19574)
    def mat(n, m):
        return [[Q(rng.randrange(-6, 7), 7) for _ in range(m)] for _ in range(n)]
    for n, m in product(range(1, 6), range(1, 6)):
        for _ in range(9):
            A, C, B = mat(n,n), mat(m,m), mat(m,n)
            D = sub(mul(C,B), mul(B,A))
            E = sub(mul(tr(A),tr(B)), mul(tr(B),tr(C)))
            assert E == [[-x for x in row] for row in tr(D)]
            L = [Q(2,3)**(i+1) for i in range(n)]
            R = [Q(1,3)**(j+1) for j in range(m)]
            score = sum(L[i]*R[j]*D[j][i]*E[i][j]
                        for i in range(n) for j in range(m))
            assert score == -sum(L[i]*R[j]*D[j][i]**2
                                 for i in range(n) for j in range(m))
            assert (score < 0) == any(any(r) for r in D)
            if n == m and score < 0:
                wrong = sub(mul(tr(C),tr(B)), mul(tr(B),tr(A)))
                shifted += (wrong != E)
            gram += 1
            G, H = mat(2,n), mat(2,m)
            F = join(G,H)
            U = [[Q(3,5), Q(-4,5)], [Q(4,5), Q(3,5)]]
            A, C = mul(U,G),mul(U,H)
            T = join(A,C)
            assert mul(tr(T),T) == mul(tr(F),F)
            assert mul(tr(U),T) == F
            common += 1
            # A sign chosen separately by system preserves both reductions.
            minusC = [[-x for x in row] for row in C]
            assert mul(tr(minusC), minusC) == mul(tr(H), H)
            wrong = join(A,minusC)
            marginal_only += (mul(tr(wrong),wrong) != mul(tr(F),F))
    assert shifted > 25 and marginal_only > 200
    print(geo,"geometries,",gram,"mixed heat forms,",shifted,
          "wrong adjoint orders detected,",common,"common lifts,",
          marginal_only,"failures of marginal-only matching")


if __name__ == "__main__":
    checks()
