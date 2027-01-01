"""Exact small matrix checks for the defect bounds. Run with assertions enabled."""

from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def tr(A):
    return sum(row[i] for i, row in enumerate(A))


def transpose(A):
    return [list(row) for row in zip(*A)]


def mul(A, *others):
    for B in others:
        assert len(A[0]) == len(B)
        BT = transpose(B)
        A = [[sum(x * y for x, y in zip(row, col))
              for col in BT] for row in A]
    return A


def linear(*terms):
    A = terms[0][1]
    assert all(len(B) == len(A) and len(B[0]) == len(A[0])
               for _, B in terms)
    return [[sum(c * B[i][j] for c, B in terms) for j in range(len(A[0]))]
            for i in range(len(A))]


def tensor(*args):
    A = [[F(1)]]
    for B in args:
        A = [[x * y for x in row for y in line] for row in A for line in B]
    return A


def pair(i, j):
    """Bell projection on coordinates i and j in the order B,C,F."""
    k, = set(range(3)) - {i, j}
    basis = list(product(range(2), repeat=3))
    return [[F(a[i] == a[j] and b[i] == b[j] and a[k] == b[k], 2)
             for b in basis] for a in basis]


def check_local():
    I, W = eye(2), eye(8)
    A, D = pair(0, 2), pair(1, 2)
    R = linear((1, W), (-1, A))
    K = mul(R, D, R)
    assert mul(A, A) == A and mul(D, D) == D
    assert mul(A, D, A) == linear((F(1, 4), A))
    assert mul(D, A, D) == linear((F(1, 4), D))
    assert mul(K, K) == linear((F(3, 4), K)) and tr(K) == F(3, 2)
    # A real representative iY has the same quadratic forms as Y.
    paulis = ([[0, 1], [1, 0]], [[0, 1], [-1, 0]], [[1, 0], [0, -1]])
    G = linear((1, W), (2, D))  # sqrt(3) times the filter at q = 1/4
    Gi = linear((1, W), (F(-2, 3), D))
    assert mul(G, Gi) == W
    basis = list(product(range(2), repeat=3))
    raw = [[F((b == u and c == f) + (c == u and b == f))
            for u in range(2)] for b, c, f in basis]
    # raw / sqrt(6) is the isometry in equation (1).
    base = [[F(c == u and b == f) for u in range(2)] for b, c, f in basis]
    assert mul(G, base) == raw
    assert mul(transpose(raw), raw) == linear((6, I))
    P = linear((F(1, 6), mul(raw, transpose(raw))))
    assert P == linear((F(1, 3), mul(G, A, G)))
    assert mul(P, P) == P
    # Partial trace at the upper limit on the message-site passing probability.
    marg = [[(P[i][j] + P[i+4][j+4])/2 for j in range(4)] for i in range(4)]
    Dcf = [row[:4] for row in D[:4]]
    assert marg == linear((F(1, 12), eye(4)), (F(2, 3), Dcf))
    A0, A1, gram = [], [], []
    for U in paulis:
        UB, UFt = tensor(U, I, I), tensor(I, I, transpose(U))
        Z = linear((1, UB), (-1, UFt))
        Zt = transpose(Z)
        A0.append((1, mul(Zt, Z)))
        A1.append((1, mul(Zt, D, Z)))
        diff = linear((1, UB), (-1, mul(G, UFt, Gi)))
        assert mul(diff, raw) == [[0, 0] for _ in range(8)]
        gram.append((1, mul(transpose(diff), diff)))
    wrong = linear((1, UB), (-1, mul(Gi, UFt, G)))
    assert mul(wrong, raw) != [[0, 0] for _ in range(8)]
    assert linear(*A0) == linear((8, R))
    assert linear(*A1) == linear((1, R), (4, K))
    # Prove the claimed spectrum without approximate eigenvalue computations.
    L = linear(*gram)
    Q = linear((1, W), (-1, P))
    T = linear((6, Q), (F(-3, 8), L))  # 1 on 40/3, 0 on 16 and 0
    assert mul(T, T) == T and mul(T, Q) == T and tr(T) == 2
    assert mul(L, P) == linear((0, W))
    assert tr(Q) == 6 and tr(L) == F(272, 3)
    for q in [F(1, 4), F(4873, 20000), F(3, 4), F(1, 64)]:
        u = 3 * (1-q) / q
        J = linear((1, linear(*A0)), (u-1, linear(*A1)))
        reduced = mul(J, linear((1, R), (1/u-1, K)))
        P2, P4 = linear((F(4, 3), K)), linear((1, R), (F(-4, 3), K))
        assert reduced == linear((u+7, P4), (u+4+3/u, P2))
        assert u + 7 == 4 + 3/q >= u + 4 + 3/u
    print("Local filter, Bell tests, Pauli sums and exact leakage spectra passed.")


def check_two_tests():
    # Columns are unnormalized Bell pairs on 12 and 13 respectively.
    for d in (2, 3, 4, 7):
        triples = list(product(range(d), repeat=3))
        A = [[F(i == j and k == x) for x in range(d)] for i, j, k in triples]
        B = [[F(i == k and j == x) for x in range(d)] for i, j, k in triples]
        assert mul(transpose(A), A) == linear((d, eye(d)))
        assert mul(transpose(B), B) == linear((d, eye(d)))
        assert mul(transpose(A), B) == eye(d)
    print("Two Bell tests with a common reference passed.")


def check_corners():
    # A dense orthogonal pair detects a diagonal term that all coordinate
    # off-diagonal entries miss. No normalization is needed for this test.
    for b, n, k in [(2, 3, 1), (2, 4, 2), (3, 3, 2), (4, 2, 1)]:
        I = eye(b)
        Diag = [[F(i == 0 and j == 0) for j in range(b)] for i in range(b)]
        e, f = [[F(1)]*b], [[F(1), F(1-b)] + [F(1)]*(b-2)]
        assert mul(e, transpose(f)) == [[0]]
        top = tensor(*([Diag]*k + [I]*(n-k)))
        low = tensor(*([Diag]*(k-1) + [I]*(n-k+1)))
        X = linear((1, top), (7, low))
        left = tensor(*([e]*k + [I]*(n-k)))
        right = transpose(tensor(*([f]*k + [I]*(n-k))))
        assert mul(left, X, right) == eye(b**(n-k))
        assert tr(top) == b**(n-k) and mul(top, top) == top
        extra = tensor(*([Diag]*(k+1) + [I]*(n-k-1)))
        assert mul(left, extra, right) != eye(b**(n-k))
        assert tr(extra) < b**(n-k)
    print("Scalar corners, sharp projections and higher-degree controls passed.")


if __name__ == "__main__":
    check_local()
    check_corners()
    check_two_tests()
