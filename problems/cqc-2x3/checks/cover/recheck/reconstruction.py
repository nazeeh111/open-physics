"""Exact Q(w) checks with complex frames. Fourier and Hadamard matrices
remain unnormalized until the conjugation or probability calculation."""

from fractions import Fraction as f
from functools import reduce

if not __debug__:
    raise RuntimeError("Run this test without Python optimization")
# Pairs represent a + b omega, with omega squared equal to -1 - omega.
N = (0, 0)
O = (1, 0)
W = [O, (0, 1), (-1, -1)]


def plus(x, y):
    return x[0] + y[0], x[1] + y[1]


def minus(x, y):
    return x[0] - y[0], x[1] - y[1]


def mult(x, y):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c - b * d


def scale(x, s):
    return x[0] * s, x[1] * s


def star(a):
    return a[0] - a[1], -a[1]


def adj(A):
    return [[star(x) for x in r] for r in zip(*A)]


def matrix(A, B, op):
    return [
        [op(a, b) for a, b in zip(r, s, strict=True)] for r, s in zip(A, B, strict=True)
    ]


def add(*mats):
    return reduce(lambda a, b: matrix(a, b, plus), mats)


def sub(a, b):
    return matrix(a, b, minus)


def times(c, A):
    return [[scale(x, c) for x in r] for r in A]


def mat(A, *mats):
    for B in mats:
        A = [
            [
                reduce(plus, (mult(a, b) for a, b in zip(row, col, strict=True)), N)
                for col in zip(*B)
            ]
            for row in A
        ]
    return A


def conj(U, A, n=1):
    return times(f(1, n), mat(U, A, adj(U)))


def tensor(A, B):
    return [[mult(a, b) for a in r for b in s] for r in A for s in B]


def diag(v):
    return [[scale(O, (i == j) * a) for j in range(len(v))] for i, a in enumerate(v)]


def eye(n):
    return diag([1] * n)


def diagonal(A):
    return [A[i][i] for i in range(len(A))]


def block(A, B, C, D):
    return [r + s for r, s in zip(A, B)] + [r + s for r, s in zip(C, D)]


def redB(M):
    return [[plus(M[i][j], M[i + 3][j + 3]) for j in range(3)] for i in range(3)]


def norm2(z):
    return mult(z, star(z))


def zero(A):
    return all(z == N for r in A for z in r)


half = f(1, 2)
phase = (f(8, 7), f(5, 7))
assert norm2(phase) == O
# qubit frame U and qutrit frame V in arbitrary coordinates
U = times(
    f(1, 5), [[scale(O, 3), scale(phase, -4)], [scale(star(phase), 4), scale(O, 3)]]
)
V = [U[0] + [N], U[1] + [N], [N, N, O]]
Dphase = [[O, N, N], [N, phase, N], [N, N, mult(phase, phase)]]
H = [[O, O], [O, scale(O, -1)]]
F = [[W[i * j % 3] for j in range(3)] for i in range(3)]
Q = (U, V, 1, 1)
R = (mat(U, H), mat(V, Dphase, F), 2, 3)
for m in (Q, R):
    for a in (0, 1):
        assert mat(adj(m[a]), m[a]) == times(m[a + 2], eye(a + 2))
for a in (0, 1):
    assert all(norm2(v) == O for r in mat(adj(Q[a]), R[a]) for v in r)


def axis(setting):
    return conj(setting[0], diag([1, -1]), setting[2])


def score(setting, e):
    return conj(setting[1], diag(e), setting[3])


Z, X = axis(Q), axis(R)
assert zero(add(mat(Z, X), mat(X, Z)))


def record(setting, T, E):
    return times(half, add(tensor(eye(2), T), tensor(axis(setting), mat(T, E))))


def reconstructed(T, C, E, k=half):
    D = mat(T, E)
    skew = sub(mat(D, C), mat(C, D))
    return times(
        half,
        add(
            tensor(eye(2), T),
            tensor(Z, D),
            tensor(X, mat(T, C)),
            tensor(mat(Z, X), times(k, skew)),
        ),
    )


def table(M, S):
    d = diagonal(conj(adj(tensor(S[0], S[1])), M, S[2] * S[3]))
    return [d[:3], d[3:]]


# Both scores nontrivial so that an incorrect skew term cannot disappear.
# This deliberately tests the Pauli conversion BEFORE anticommutation.
T = times(f(1, 3), eye(3))
C = score(R, [f(1, 12), 0, -f(1, 12)])
E = score(Q, [f(1, 8), -f(1, 8), 0])
D = mat(T, E)
skew = sub(mat(D, C), mat(C, D))
assert not zero(skew) and adj(skew) == times(-1, skew)
off = add(mat(T, C), times(half, skew))
M = conj(tensor(U, eye(3)), times(half, block(add(T, D), off, adj(off), sub(T, D))))
assert M == reconstructed(T, C, E) and redB(M) == T and adj(M) == M
for k in (-half, 0, f(1, 4), 1):
    assert M != reconstructed(T, C, E, k)
print("block-to-tensor identity exact, four incorrect skew coefficients detected")
# Repeated-score coherence, empty column and score sign changes.
for first, other in [(Q, R), (R, Q)]:
    for empty in (False, True):
        P = (
            diag([f(1, 2), 0, f(1, 2)])
            if empty
            else times(
                f(1, 4), [[O, phase, N], [star(phase), O, N], [N, N, scale(O, 2)]]
            )
        )
        T = conj(first[1], P, first[3])
        assert (
            mat(T, T) == times(half, T)
            and adj(T) == T
            and reduce(plus, diagonal(T), N) == O
        )
        for sgn in (-1, 1):
            e = [sgn, sgn, -sgn]
            E = score(first, e)
            assert mat(T, E) == mat(E, T)
            M = record(first, T, E)
            assert redB(M) == T and M == adj(M)
            assert M == (
                reconstructed(T, times(0, T), E)
                if first == Q
                else reconstructed(T, E, times(0, T))
            )
            p = diagonal(P)
            assert table(M, first) == [
                [scale(p[j], (1 + s * e[j]) * half) for j in range(3)] for s in (1, -1)
            ]
            p2 = diagonal(conj(adj(other[1]), T, other[3]))
            assert table(M, other) == [[scale(v, half) for v in p2]] * 2
print("8 exact record checks passed, including both orientations and empty columns")
# TC can vanish while C is nonzero in the algebraic implication.
T = score(R, [half, 0, half])
C = score(R, [0, 1, 0])
E = score(Q, [half] * 3)
assert zero(mat(T, C)) and not zero(C) and not zero(mat(T, E))
assert reconstructed(T, C, E) == record(Q, T, E)
print("nonzero score on kernel passed")
