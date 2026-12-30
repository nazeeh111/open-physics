"""Check the collective-spin identities on all 128 computational rows.

Integers store a Gaussian number in the two components of a Python complex.
A small explicit bound on every component and partial sum guarantees exactness.
The separate audit uses formal Gaussian pairs on weight coordinates.
"""
from itertools import combinations, product
from functools import lru_cache

BITS = range(128)
AXES = range(3)
I = ((1, 0), (0, 1))
S = (((0, 1), (1, 0)), ((0, 1j), (-1j, 0)), ((1, 0), (0, -1)))
X, Y, Z = AXES


def check(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def bounded(v):
    for x in v:
        check(x.real == int(x.real) and x.imag == int(x.imag)
              and max(abs(x.real), abs(x.imag)) < 10**6, "Gaussian integer bound")
    return tuple(v)


def vadd(a, b, scale=1):
    check(abs(scale) < 100, "small scalar")
    return bounded([x+scale*y for x, y in zip(a, b, strict=True)])


def dot(a, b):
    # Inputs below 10^6 on both components give at most
    # 2 * 128 * 10^12 < 2^53 for every component of every partial sum.
    return sum(x.conjugate()*y for x, y in zip(a, b, strict=True))


def gram(A, B):
    return tuple(tuple(dot(a, b) for b in B) for a in A)


def shift(v, i, r):
    s = 1 << i
    if r == Z:
        return [(-x if j & s else x) for j, x in enumerate(v)]
    if r == X:
        return [v[j ^ s] for j in BITS]
    return [(1j if j & s else -1j)*v[j ^ s] for j in BITS]


@lru_cache(maxsize=200)
def J(r, v):
    return bounded([sum(t) for t in zip(*(shift(v, i, r) for i in range(7)))])


def JM(r, A):
    return tuple(J(r, x) for x in A)


def K(i, j, A):
    if i == j:
        return tuple(vadd(J(i, J(i, v)), v, -21) for v in A)
    return tuple(vadd(J(i, J(j, v)), J(j, J(i, v))) for v in A)


def right(A, M):
    return tuple(bounded([r*x+s*y for x, y in zip(*A)]) for r, s in zip(*M))


def scale(a, A):
    return tuple(tuple(a*x for x in v) for v in A)


def base():
    U = bounded([5*(x == 0)+(x.bit_count() == 4) for x in BITS])
    H = {sum(1 << (j-1) for j in range(1, 8) if (k & j).bit_count() % 2)
         for k in range(8)}
    Q = bounded([5*(x in H)-U[x] for x in BITS])
    return (U, U[::-1]), (Q, Q[::-1])


def coefficients():
    U, Q = base()
    L = [right(JM(i, U), S[i]) for i in AXES]
    check(gram(U, Q) == scale(0, I), "orthogonality")
    check(gram(U, U) == scale(60, I) and gram(Q, Q) == scale(140, I), "norms")
    check(tuple(tuple(map(sum, zip(*triple))) for triple in zip(*L)) == scale(7, U),
          "sum of L")
    for i in AXES:
        check(JM(i, Q) == scale(-1, right(Q, S[i])), "J on Q")
        check(gram(U, JM(i, U)) == scale(140, S[i]), "J on U")
        for j in AXES:
            factor = 140*(10*(i == j)-1)
            check(gram(L[i], L[j]) == scale(factor, I), "L Gram")
            check(gram(U, JM(i, L[j])) == scale(factor, S[i]), "mixed J")
    for i in AXES:
        for j in AXES:
            check(gram(U, K(i, j, U)) == scale(0, I), "quadrupole of U")
            check(K(i, j, Q) == scale(-20*(i == j), Q), "quadrupole of Q")
            for m in AXES:
                H = gram(U, K(i, j, L[m]))
                check(H == scale(H[0][0], I), "scalar mixed quadrupole")
    for i, j, k in [(X, Y, Z), (Y, Z, X), (Z, X, Y)]:
        # Matrix of 2*F_k(z) in the coordinate order i,j,k.
        M = ((-6, -2, 1), (-2, -6, 1), (1, 1, 12))
        for s, u in enumerate((i, j, k)):
            for t, v in enumerate((i, j, k)):
                want = scale(2800*M[s][t], I)
                check(gram(L[u], K(k, k, L[v])) == want, "diagonal coefficients")
                sign = (0, 1, -1)[(t-s) % 3]
                want = scale(-16800j*sign, S[k])
                check(gram(L[u], K(i, j, L[v])) == want, "cross coefficients")
    print("All collective, diagonal and cross coefficients hold.", flush=True)


def phases():
    U, Q = base()
    for z in (1, -1, 1j):
        V = tuple(vadd(a, c, z) for a, c in zip(U, Q))
        check(gram(V, V) == scale(200, I), "norm of phase family")
        total = 0
        for w in (1, 2):
            for support in combinations(range(7), w):
                for ops in product(AXES, repeat=w):
                    T = V
                    for i, r in zip(support, ops):
                        T = tuple(bounded(shift(x, i, r)) for x in T)
                    check(gram(V, T) == scale(0, I), "Pauli at one of three phases")
                    total += 1
        check(total == 210, "Pauli count")
        print("Phase", z, "all", total, "tests give zero.", flush=True)


def weight_four():
    # A family of 35 columns. Project onto the 35 weight-four coordinates.
    U, Q = base()
    ids = [x for x in BITS if x.bit_count() == 4]
    pivots = {}
    for i, j in combinations(range(7), 2):
        for a, b in product(AXES, repeat=2):
            v = shift(shift(Q[0], i, a), j, b)
            row = [int(v[x].real+v[x].imag) for x in ids]
            check(not sum(row), "symmetric complement")
            for h, y in enumerate(row):
                if y % 257:
                    if h not in pivots:
                        u = pow(y, -1, 257)
                        pivots[h] = [t*u % 257 for t in row]
                        break
                    nextrow = [(t-y*z) % 257 for t, z in zip(row, pivots[h])]
                    row[:] = nextrow
    check(len(pivots) == 34, "rank on the Q endpoint")
    print("Projection to weight four has rank 34.", flush=True)


if __name__ == "__main__":
    coefficients()
    phases()
    weight_four()
