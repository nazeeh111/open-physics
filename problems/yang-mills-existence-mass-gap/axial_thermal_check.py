"""Finite controls for Local contractions and the low-temperature pressure
of Wilson transfers.  Run with python3 -ISB axial_thermal_check.py.

The algebra checks use integer tensors and rational arithmetic.  The angle
sample is a floating-point diagnostic.  No gauge trajectory is simulated.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import asinh, ceil, pi, sin


def geometry():
    # Check both copies at independent positions.  Each list of four
    # projected groups is in circular order.  Endpoints are doubled.
    count = 0
    last = 0
    for n in range(2, 18, 2):
        speed = n*asinh(sin(pi/n))/pi
        assert last < speed < 1
        last = speed
        spacing = 256
        half = n*spacing
        for a in range(n):
            j = (2*a+1) % (2*n)
            odd = min(j, 2*n-j)
            assert odd in range(1, n, 2)
            d = odd*spacing
            for i, j in product(range(1, 32), repeat=2):
                q = i*half//32 - d
                r = j*half//32 - d
                y = [-q, 2*d+q, 2*half-r, 2*half+2*d+r, 4*half-q]
                gaps = [b-a for a, b in zip(y, y[1:])]
                assert gaps == [2*(d+q), 2*(half-d)-q-r,
                                2*(d+r), 2*(half-d)-q-r]
                assert min(gaps) >= 2*half//32
                count += 1
    # Nondividing meshes.  Distances are now measured in lattice steps.
    # Use exact integer rounding before either distribution of remainders.
    walls = 0
    for n, k, v in product((2, 4, 8, 10), (3, 7, 23), (8, 13, 61)):
        L = 2**42*n*n + 4
        d = 2**30*k
        N = L*k
        width = 4*ceil(F(k*v, 4))
        nwall = 2*n+2
        centers = [F(j*N, nwall) for j in range(nwall+1)]
        left = [4*((c-3*width-d)//4) for c in centers]
        assert left[-1] == left[0]+N
        for j in range(nwall):
            total = left[j+1]-left[j]
            m, rem = divmod(total-(6*width+2*d), width)
            b = 6*width+2*d+rem
            assert m >= 2 and b % 4 == 0
            assert b+m*width == total and b <= 10*width+4*d
            assert left[j]+2*width+4 < centers[j]-d//2
            assert centers[j]+d//2 < left[j]+b-2*width-4
            assert centers[j+1]-centers[j]-d+8 < F(N, 2*n+1)
            walls += 1
    return count, walls


def multiply(A, B):
    cols = list(zip(*B))
    return [[sum(a*b for a, b in zip(row, col)) for col in cols] for row in A]


def matrix_sum(matrices):
    it = iter(matrices)
    out = [row[:] for row in next(it)]
    for X in it:
        out = [[u+v for u, v in zip(x, y)] for x, y in zip(out, X)]
    return out


def power(A, m):
    assert m >= 1
    result = A
    for _ in range(m-1):
        result = multiply(result, A)
    return result


def trace(A):
    return sum(row[i] for i, row in enumerate(A))


def norm2(A):
    return sum(x*x for row in A for x in row)


def determinant(A):
    if not A:
        return 1
    return sum((-1)**i*val*determinant([r[:i]+r[i+1:] for r in A[1:]])
               for i, val in enumerate(A[0]))


def positive(A):
    I = range(len(A))
    assert all(A[i][j] == A[j][i] for i, j in product(I, repeat=2))
    for k in range(1, len(A)+1):
        for ids in combinations(I, k):
            assert determinant([[A[i][j] for j in ids] for i in ids]) >= 0


def cycles():
    # The prescribed harmonic p=2 sees four transitions of minimum
    # energy sum.  There are terms of both signs at the same frequency.
    E = (1, 1, 2, 2, 3)
    Q = (1, 1, 3, 3, 5)
    I = range(len(E))
    def entry(i, j):
        return -1 if (i, j) == (3, 1) else 1

    D = [[entry(i, j) if Q[i]-Q[j] == 2 and E[i]+E[j] == 3 else 0
          for j in I] for i in I]
    adjoint = list(zip(*D))
    for n in (2, 4):
        sums = []
        for path in product(I, repeat=2*n):
            if sum(E[i] for i in path) != 3*n:
                continue
            value = 1
            for step, i in enumerate(path):
                j = path[step-1]
                if step % 2:
                    i, j = j, i
                if Q[i]-Q[j] != 2:
                    break
                value *= entry(i, j)
            else:
                assert all(E[i]+E[path[a-1]] == 3 for a, i in enumerate(path))
                sums.append(value)
        assert min(sums) < 0 < max(sums)
        assert sum(sums) == trace(power(multiply(adjoint, D), n)) == 2**(n+1)


def transfers(signed):
    # Two values on each half-side, two on each horizontal face.
    X = range(2)
    Q = list(product(X, repeat=2))
    pairs = range(4)
    h = (16, 15)
    d = h[0]*h[1]
    J2 = sum(z*z for z in h)
    # w/d and wt/d are reciprocal weights on a side pair.
    w = [h[i]*h[1-j] for i, j in Q]
    wt = [h[j]*h[1-i] for i, j in Q]
    assert all(a*b == d*d for a, b in zip(w, wt))

    def K(i, j, a, b):
        if i != j:
            return (-1)**a if signed else 1
        return 4+a+2*b if i == 0 else 3+2*a+b

    for a, b in Q:
        positive([[K(i, j, a, b)-2*(i == j) for j in X] for i in X])

    # F*F <= J tensor J, E >= 16 I.  The last inequality implies
    # (Tr sqrt(E))^2 >= Tr E + 4*3*16 by expanding the square.
    positive([[h[i]*h[j]*((i, j) == (r, s)) -
               sum(K(i, j, a, b)*K(r, s, a, b) for a, b in Q)
               for r, s in Q] for i, j in Q])
    E = [[sum(K(i, r, a, b)*K(j, s, a, b) for a, b in Q)
          for r, s in Q] for i, j in Q]
    positive([[E[i][j]-16*(i == j) for j in pairs] for i in pairs])
    assert J2 <= trace(E)+4*3*16

    F1 = {}
    for u, (i, j) in enumerate(Q):
        for v, (r, s) in enumerate(Q):
            F1[u, v] = [[sum(K(i, r, a, c)*K(j, s, b, c) for c in X)
                         for b in X] for a in X]
    R = [[F1[i//2, j//2][i % 2][j % 2] for j in range(8)] for i in range(8)]
    T = matrix_sum(F1[q, q] for q in pairs)
    assert R != [list(row) for row in zip(*R)]
    assert multiply(F1[0, 0], F1[0, 3]) != multiply(F1[0, 3], F1[0, 0])

    def tall(u, v):
        out = F1[u[0], v[0]]
        for i, j in zip(u[1:], v[1:]):
            out = multiply(out, F1[i, j])
        return out

    def weighted(A, B):
        return sum(w[i//2]*wt[j//2]*A[i][j]*B[i][j]
                   for i, j in product(range(8), repeat=2))

    for m in (2, 3, 4):
        Rm = power(R, m)
        Tm = power(T, m-1)
        Xs = list(product(pairs, repeat=m-1))
        p = q = 0
        for i, j in product(pairs, repeat=2):
            linear = matrix_sum(tall((i,)+r, r+(j,)) for r in Xs)
            assert linear == [[Rm[2*i+a][2*j+b] for b in X] for a in X]
            start = matrix_sum(tall((i,)+r, (j,)+r) for r in Xs)
            stop = matrix_sum(tall(r+(i,), r+(j,)) for r in Xs)
            assert start == multiply(F1[i, j], Tm)
            assert stop == multiply(Tm, F1[i, j])
            p += w[i]*w[j]*norm2(start)
            q += wt[i]*wt[j]*norm2(stop)
        assert weighted(Rm, Rm)**2 <= p*q
        assert max(p, q) <= (d*J2)**2*norm2(Tm)

    def wall(b, j, m):
        # One open interval of b cells.  A matrix unit acts on the
        # unmatched seam label between cells j-1 and j.
        assert min(j, b-j) > 2
        basis = {}
        grams = {}
        closures = {}
        for a, c in Q:
            unit = [[int(i//2 == k//2 and i % 2 == a and k % 2 == c)
                     for k in range(8)] for i in range(8)]
            block = multiply(multiply(power(R, j), unit), power(R, b-j))
            basis[a, c] = block
            closures[a, c] = trace(multiply(block, power(R, m)))
        assert matrix_sum(basis[a, a] for a in X) == power(R, b)
        for i, k in product(Q, repeat=2):
            grams[i, k] = weighted(basis[i], basis[k])
        cap = (J2*trace(power(E, b-1)))**2
        return grams, closures, cap, weighted(power(R, m), power(R, m)), basis

    g1, z1, cap1, norm1, B1 = wall(7, 3, 2)
    g2, z2, cap2, norm2b, B2 = wall(8, 4, 3)
    tests = 0
    for number, p in enumerate(permutations(Q)):
        # Includes swap and controlled permutations, with signs.
        terms = [((a, c), (b, e), 1 if number == 0 else (-1)**(i+number))
                 for i, ((a, b), (c, e)) in enumerate(zip(Q, p))]
        actual = sum(x*y*g1[i, k]*g2[j, l]
                     for i, j, x in terms for k, l, y in terms)
        assert actual <= d**4*cap1*cap2
        value = sum(x*z1[i]*z2[j] for i, j, x in terms)
        assert d**8*value**2 <= actual*norm1*norm2b
        if p == tuple((b, a) for a, b in Q):
            # Compare the Gram computation to an explicit 64 by 64 matrix.
            explicit = 0
            for i, j, u, v in product(range(8), repeat=4):
                y = sum(sign*B1[a][i][j]*B2[b][u][v]
                        for a, b, sign in terms)
                explicit += w[i//2]*wt[j//2]*w[u//2]*wt[v//2]*y*y
            assert actual == explicit
        tests += 1
    return tests


def upper_root(b):
    # Integer Newton iteration for the 24th root of floor(M^24/b).
    M = 2**48
    a = M**24*b.denominator
    x = a//b.numerator
    u = 1 << ((x.bit_length()+23)//24)
    while True:
        v = (23*u+x//u**23)//24
        if v >= u:
            break
        u = v
    assert u**24*b.numerator <= a < (u+1)**24*b.numerator
    return F(u+1, M)


def curve():
    # Independent integer-root implementation of the exchange
    # certificate also used for the relative-thermal companion.
    N = 1024
    M = 2**48
    c = F(439, 512)
    A = F(71, 256)
    h = F(9, 32)
    assert c+A/2 <= 1 and h-A == F(1, 256)
    first = second = 0
    data = []
    for j in range(N+1):
        x = F(j, N)
        r = (1-x*x)/(1+x*x)
        u = h+c*r-A/(1+r)
        q = A/2+2*c/(1+x*x)
        w = 2*c*x/(1+x*x)
        assert u == 1-x*x*q
        data.append((x, u, q, w))
    for left, right in zip(data, data[1:]):
        l, u, q, w = left
        v, uv, qv, wv = right
        assert u > uv > 0 and q >= qv and 0 <= w < wv
        hi = q*(upper_root(uv)-1)/(1-uv)
        if w > 0:
            b = u*upper_root(w)/w-1
            hi = min(hi, b/(l*l if b > 0 else v*v))
        at = l if hi > 0 else v
        first += ceil((1-at*at)*hi*M/2)
        second += ceil((upper_root(h-A*v*v)-1)*M)
    assert (first, second) == (-23539659575275578, 23272235979864735)
    assert 2000*(first+second) < -N*M


if __name__ == "__main__":
    projections, cuts = geometry()
    cycles()
    trials = transfers(False)+transfers(True)
    curve()
    print(projections, "independent projection spacings and", cuts, "wall placements")
    print("Two Fourier cycle tests, six doubled endpoint tests and", trials, "joint wall tests")
    print("1024 exchange intervals verified by integer-root enclosures")
    print("Finite diagnostics only")
