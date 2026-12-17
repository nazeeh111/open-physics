#!/usr/bin/env python3
"""Independent exact arithmetic for the thermal pressure comparison.

The matrices test local identities and finite Fourier symbols. The program
does not estimate the thermodynamic or continuum pressure numerically.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod


def transpose(a):
    return [list(v) for v in zip(*a)]


def matmul(a, b):
    bt = transpose(b)
    return [[sum(x*y for x, y in zip(row, col)) for col in bt] for row in a]


def matadd(a, b, coeff=1):
    return [[x+coeff*y for x, y in zip(row, col)] for row, col in zip(a, b)]


def identity(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def inverse(a):
    n = len(a)
    mat = [list(row)+col for row, col in zip(a, identity(n))]
    for i in range(n):
        j = next(j for j in range(i, n) if mat[j][i])
        mat[i], mat[j] = mat[j], mat[i]
        d = mat[i][i]
        mat[i] = [x/d for x in mat[i]]
        for j in range(n):
            if i == j:
                continue
            m = mat[j][i]
            mat[j] = [x-m*y for x, y in zip(mat[j], mat[i])]
    out = [row[n:] for row in mat]
    assert matmul(a, out) == identity(n)
    return out


def pressure_resolvent():
    # Differentiate T=(J*J+dI)^(-1)J* explicitly, then compare with
    # the expression using the residual I-JT from the paper.
    tested = 0
    for m, n in ((2, 3), (3, 3), (5, 2), (7, 4)):
        for seed, d in product(range(5), (Q(1, 2), Q(1, 7))):
            j = [[Q((seed+2*i+k*k) % 7-3, 5) for k in range(n)] for i in range(m)]
            e = [[Q((2*seed+i*i+k) % 5-2, 3) for k in range(n)] for i in range(m)]

            jt, et = transpose(j), transpose(e)
            a = matadd(matmul(jt, j), identity(n), d)
            u = inverse(a)
            t = matmul(u, jt)
            da = matadd(matmul(et, j), matmul(jt, e))
            dt = matmul(u, matadd(et, matmul(da, t), -1))
            res = matadd(identity(m), matmul(j, t), -1)
            check = matadd(matmul(matmul(u, et), res), matmul(matmul(t, e), t), -1)
            assert dt == check
            tested += 1
    print(f"Exact regularized inverse derivatives: {tested}")


def qmul(a, b):
    w, x, y, z = a
    r, s, t, u = b
    return (w*r-x*s-y*t-z*u, w*s+x*r+y*u-z*t,
            w*t-x*u+y*r+z*s, w*u+x*t-y*s+z*r)


def qsum(*terms):
    return tuple(map(sum, zip(*terms)))


def conj(a):
    return (a[0], -a[1], -a[2], -a[3])


def negative(a):
    return tuple(-x for x in a)


def adj(a, x):
    return qmul(qmul(a, x), conj(a))


def face_variations():
    # Quaternionic SU(2) plaquettes, including a repeated transverse
    # edge when the fourth period has length one.
    vectors = [(Q(0), Q(i == 1), Q(i == 2), Q(i == 3)) for i in (1, 2, 3)]
    zero = (Q(0),)*4
    points = [(Q(3, 5),)+tuple(Q(4, 5)*v for v in x[1:]) for x in vectors]
    tested = repeated = 0
    for wrap in (False, True):
        words = product(points, repeat=3 if wrap else 4)
        for word in words:
            index = (0, 1, 0, 2) if wrap else (0, 1, 2, 3)
            a, b, c, d = [word[j] for j in index]
            links = (a, b, conj(c), conj(d))
            face = qmul(qmul(a, b), conj(qmul(d, c)))

            for edge, w in product(range(len(word)), vectors):
                va, vb, vc, vd = [w if j == edge else zero for j in index]
                dlinks = (qmul(va, a), qmul(vb, b), negative(qmul(conj(c), vc)),
                          negative(qmul(conj(d), vd)))
                diff = zero
                for j in range(4):
                    val = (Q(1), Q(0), Q(0), Q(0))
                    for i, y in enumerate(links):
                        val = qmul(val, dlinks[i] if i == j else y)
                    diff = qsum(diff, val)
                y = qmul(diff, conj(face))
                formula = qsum(va, adj(a, vb), negative(adj(face, qsum(adj(d, vc), vd))))
                assert y == formula
                assert -diff[0] == sum(u*v for u, v in zip(face, y))
                tested += 1
                repeated += wrap
    print(f"Exact quaternion variations: {tested}, including {repeated} at circumference one")


def cylinder_green():
    # Reconstruct the two real twisted diagonal Green entries by rational
    # matrix inversion. This includes the exceptional self-edges at R=1
    # and the double unoriented edge at R=2.
    tested = 0
    for r, z in product(range(1, 11), (Q(1, 13), Q(1, 2), Q(3, 4), Q(15, 16))):
        s = (1-z)**2/z
        bulk = z/(1-z**2)
        shifts = []
        for sign in (1, -1):
            shift = [[Q(0)]*r for _ in range(r)]
            for j in range(r):
                shift[j][(j+1) % r] = Q(sign if j == r-1 else 1)
            neg_lap = matadd(matadd(shift, transpose(shift)), identity(r), -(s+2))
            cov = inverse(matadd([[Q(0)]*r for _ in range(r)], neg_lap, -1))
            diag = bulk*(1+sign*z**r)/(1-sign*z**r)
            assert all(row[j] == diag for j, row in enumerate(cov))
            shifts.append(Q(2, 3)*s*(diag-bulk))
            tested += 1
        assert shifts[0] > 0 > shifts[1] and abs(shifts[1]) < shifts[0]
    print(f"Exact twisted Green matrices: {tested}")


def casimirs():
    # Direct fourth character moment using the weights on a fixed SU(2)
    # Cartan line times the independent radial fourth moment of a 3-vector.
    moment = []
    for n in range(26):
        weights = [n-2*j for j in range(n+1)]
        c = n*(n+2)
        q = 15*Q(sum(i**4 for i in weights), n+1)
        assert 3*sum(i*i for i in weights) == (n+1)*c
        assert q == 3*c*c-4*c
        moment.append(q)
    tested = 0
    for n, m in product(range(1, 26, 2), repeat=2):
        c1, c2 = n*(n+2), m*(m+2)
        metric = Q(3, c1)
        ratio = Q(c2, c1)
        # Rescale to the first trace metric before comparing.
        raw = 6*metric**2*(moment[m]/ratio-moment[n])/24
        closed = Q(9, 4)*metric*(c2-c1)
        assert raw == closed
        if (n, m) == (1, 3):
            assert raw == 27
        tested += 1
    print(f"SU(2) fourth trace moments: {len(moment)}, paired comparisons: {tested}")


def tensor_consistency():
    # Compare a direct radial polynomial with the dimension-weighted
    # Casimir formula. Check separately by the SU(2) tensor recursion.
    tested = 0
    for b, n, theta in product((3, 8, 10, 14, 24, 248), range(2, 21),
                               (Q(1, 10), Q(2, 3), Q(3), Q(19, 2))):
        gamma = theta*n*(n-1)/(2*(1+n*theta))
        q1 = Q(b*b)
        tensor = n*q1 + n*(n-1)*b*(b+2)
        mean = b*(1+n*theta)/(1+theta)
        second = (q1+theta*tensor)/(1+theta)
        scalar = Q(3*b, 4)*(second/mean-q1/b)
        radial = Q(3, 2)*gamma*b*(b+2)
        assert scalar == radial
        if b == 3:
            decomposition = {0: 1}
            for _ in range(n):
                out = {}
                for k, mult in decomposition.items():
                    for child in (k+1, k-1):
                        if child >= 0:
                            out[child] = out.get(child, 0)+mult
                decomposition = out
            dim = sum((k+1)*mult for k, mult in decomposition.items())
            raw = sum((k+1)*mult*(k*(k+2))**2 for k, mult in decomposition.items())
            assert dim == 2**n and raw == dim*tensor
        tested += 1
    print(f"Tensor mixtures: {tested}")


def interpolation():
    # epsilon=1/8, alpha=1/2. Choosing perfect eighth powers gives an
    # exact rational test of both asymptotic scales.
    tested = 0
    for m in range(2, 11):
        a = [Q(1, 4*m)]*m
        a[1] += 1-sum(a)
        c = sum(j*x for j, x in enumerate(a))
        previous = 0
        for p in range(3, 9):
            n = 2**(8*p)
            h = Q(2**p, n**m)
            weights = [x-h*prod(Q(n-i, j-i) for i in range(m) if i != j)
                       for j, x in enumerate(a)]
            assert min(weights) > 0
            assert sum(weights)+h == 1
            for j in range(1, m+1):
                difference = sum((x-y)*comb(i, j) for i, (x, y)
                                 in enumerate(zip(a, weights))) - h*comb(n, j)
                leading = (-1)**(j+1)*difference/(c*2**j)
                if j < m:
                    assert leading == 0
                else:
                    assert (-1)**m*leading == h*comb(n, m)/(c*2**m)
                    assert abs(leading) > previous
                    previous = abs(leading)
            assert h*n**m/2**(2*p) == Q(1, 2**p)
            assert max(abs(x-y) for x, y in zip(a, weights)) < Q(1, 2**p)
            tested += 1
    print(f"Positive interpolated measures with exact matching: {tested}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization to keep the assertions.")
    pressure_resolvent()
    face_variations()
    cylinder_green()
    casimirs()
    tensor_consistency()
    interpolation()
