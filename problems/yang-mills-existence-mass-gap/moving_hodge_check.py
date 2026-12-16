"""Independent rational test of the paired curl and temporal action identities.

Models the chain by two spatial components and a scalar vertex/face.
A nonflat pair has Dd != 0. No Wilson or continuum estimate is inferred.
"""
from fractions import Fraction as Q


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def add(x, y):
    return tuple(a+b for a, b in zip(x, y, strict=True))


def mul(q, x):
    return tuple(q*a for a in x)


def sub(x, y):
    return add(x, mul(-1, y))


def green_solution(k, mat, source):
    """Solve Dirichlet difference plus fixed matrix exactly."""
    d = len(mat)
    n = (k-1)*d
    x = [[Q(0)]*(n+1) for _ in range(n)]
    for i in range(n):
        t, a = divmod(i, d)
        x[i][i] = Q(2)
        if t:
            x[i][i-d] = -1
        if i+d < n:
            x[i][i+d] = -1
        for j, val in enumerate(mat[a]):
            x[i][t*d+j] += val
        x[i][-1] = source[t][a]
    for i in range(n):
        p = x[i][i]
        assert p > 0
        x[i] = [Q(val)/p for val in x[i]]
        for j in range(n):
            if j != i and x[j][i]:
                x[j] = sub(x[j], mul(x[j][i], x[i]))
    return [tuple(x[t*d+j][-1] for j in range(d)) for t in range(k-1)]


def case(k, d, D, a, F):
    # Column d, row D, initial displacement a.
    P = [[d[i]*d[j]+D[i]*D[j] for j in range(2)] for i in range(2)]
    U = [a] + green_solution(k, P, [a]+[(0, 0)]*(k-2)) + [(0, 0)]
    W = [-sum(dot(d, u) for u in U[t+1:k]) for t in range(k)]
    J = [sub(sub(U[t+1], U[t]), mul(W[t], d)) for t in range(k)]
    C = U[-2]
    assert J[-1] == mul(-1, C)
    for t in range(1, k):
        assert sub(J[t], J[t-1]) == mul(dot(D, U[t]), D)
    DU = [dot(D, u) for u in U[1:k]]
    E0 = sum(dot(j, j) for j in J) + sum(x*x for x in DU)
    mixed = sum(W[t]*dot(d, J[t]) for t in range(k))
    assert E0 == -dot(a, J[0])-mixed
    assert E0 == dot(a, C)+dot(D, a)*sum(DU)-mixed
    Y = [(Q(3*t-1, 5), Q(-t*t+2*t, 7)) if t else (0, 0)
         for t in range(k+1)]
    M = [[dot(D, D)]]
    R = sum(x[0] for x in green_solution(k, M, [(1, )]+[(0, )]*(k-2)))
    source = [(dot(D, d)*dot(d, u), ) for u in U[1:k]]
    error = sum(x[0] for x in green_solution(k, M, source))
    assert sum(DU) == R*dot(D, a)-error
    old = [sub(Y[t+1], Y[t]) for t in range(k)]
    mag = [F+dot(D, y) for y in Y[1:k]]
    action = sum(dot(add(v, j), add(v, j))-dot(v, v)
                 for v, j in zip(old, J))
    action += sum((y+u)**2-y**2 for y, u in zip(mag, DU))
    main = dot(a, C)-2*dot(Y[k], C)+R*((F+dot(D, a))**2-F**2)
    assert action == main-mixed-(2*F+dot(D, a))*error
    return (bool(mixed), bool(error), bool(dot(Y[k], C)),
            sum(dot(d, v)**2 for v in J) != 0)


cases = [case(k, (Q(1), Q(-1)), (Q(1), Q(z, 2)), (Q(2), Q(3)), Q(-5, 7))
         for k in range(2, 10) for z in range(-2, 5)]
counts = tuple(sum(row[i] for row in cases) for i in range(4))
assert min(counts) > 0
print(len(cases), "Hodge identities verified, sign and term controls", counts)
