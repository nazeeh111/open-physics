"""Exact independent SO(3) sign, vertical projection and bracket tests."""
from fractions import Fraction as Q
from itertools import product

I = tuple(tuple(Q(i == j) for j in range(3)) for i in range(3))
Z = (Q(0),) * 3


def add(*args):
    return tuple(map(sum, zip(*args)))


def scale(c, a):
    return tuple(c * v for v in a)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    return tuple(a[(j + 1) % 3] * b[(j + 2) % 3] -
                 a[(j + 2) % 3] * b[(j + 1) % 3] for j in range(3))


def inverse(A):
    return tuple(zip(*A))


def apply(A, x):
    return tuple(dot(a, x) for a in A)


def compose(A, B):
    return inverse(tuple(apply(A, col) for col in inverse(B)))


def rotation(n, m):
    c, s = Q(m*m-n*n, m*m+n*n), Q(2*m*n, m*m+n*n)
    return ((c, -s, Q(0)), (s, c, Q(0)), I[2])


def rank(rows):
    A = list(rows)
    d = 0
    for j in range(len(A[0])):
        piv = next((i for i in range(d, len(A)) if A[i][j]), None)
        if piv is None:
            continue
        A[d], A[piv] = A[piv], A[d]
        row = scale(1 / A[d][j], A[d])
        for i in range(d+1, len(A)):
            A[i] = add(A[i], scale(-A[i][j], row))
        d += 1
    return d


def path_check(R, S, H):
    # Parallel edges at v=0 meet the same neighbor in both orientations.
    edges = ((0, 1, R), (1, 0, S), (0, 1, S), (0, 0, R), (0, 0, S))
    for U in (R, S, H):
        assert compose(U, inverse(U)) == I

    def M(x):
        return add(scale(7, x), *(scale(-1, apply(A, x))
                                  for A in (R, S, inverse(R), inverse(S))))

    for b in I:
        values = [Z, Z]
        for i, j, U in edges:
            V = compose(H if i == 0 else I, compose(U, inverse(H) if j == 0 else I))
            hb = apply(H, b)
            active = add(hb if i == 0 else Z,
                         scale(-1, apply(V, hb)) if j == 0 else Z)
            # X=Y-B gives -active on source, +Ad(V^-1)active on target.
            values[i] = add(values[i], scale(-1, active))
            values[j] = add(values[j], apply(inverse(V), active))
        assert values[0] == scale(-1, apply(H, M(b)))
        assert values[1] == add(apply(inverse(R), b), apply(S, b),
                                apply(inverse(S), b))

    # Brackets at h=identity, with fiber coordinates (h,a,t).
    span = [b + scale(-1, M(b)) + b for b in I]
    for b, c in product(I, repeat=2):
        z = cross(b, c)
        A = add(cross(c, M(b)), scale(-1, cross(b, M(c))), M(z))
        span.append(Z + A + scale(-1, z))
        for d in I:
            span.append(Z + cross(d, A) + Z)
    assert rank(span) == 9


# p-rotation generator contraction with any symmetric Hessian vanishes.
y = (Q(2), Q(-5), Q(11))
for e, f in product(I, repeat=2):
    assert dot(e, cross(f, y)) + dot(f, cross(e, y)) == 0

# Test real fiber projection with a vertical linear combination killing
# the reduced derivative. V is a common multiplier in the missing fibers.
f = (Q(3, 5), Q(4, 5))
for a, b, c in product(range(-2, 3), repeat=3):
    normal = (f[1], -f[0])
    X = [add(scale(a, f), scale(q, normal)) for q in (b, c)]
    Y = [add(x, scale(-dot(x, f), f)) for x in X]
    D = add(X[0], scale(-1, X[1]))
    assert D == add(Y[0], scale(-1, Y[1]))
    assert dot(D, D) <= 2 * (sum(dot(x, x) for x in X) - 2*a*a)

perm = (I[1], I[2], I[0])
rotations = [I, perm, rotation(1, 2), compose(perm, rotation(3, 4))]
for triple in product(rotations, repeat=3):
    path_check(*triple)
print('checked 64 SO(3) moving-frame loop/star cases of rank 9, '
      '9 rotation contractions and 125 real projection cases')
