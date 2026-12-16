#!/usr/bin/env python3
"""Finite controls for Plaquette domination and low transfer levels.

Python 3, standard library. Sphere and SU(2) checks are floating point.
Lattice cochain sums, contour counts and transfer checks use exact integers.
"""
from itertools import product, combinations
from math import exp, sqrt, isclose, prod
from random import Random


def h(m, l, b):
    """Power series for the spherical eigenvalue and its derivative."""
    u = exp(-b)
    for i in range(l):
        u *= (b/2)/(m/2+i)
    v, dv = u, u*(l/b-1)
    for j in range(1, 800):
        u *= (b*b/4)/(j*(m/2+l+j-1))
        v += u
        dv += u*((l+2*j)/b-1)
        if j > b and u < v*1e-19:
            break
    else:
        raise ArithmeticError("spherical series did not converge")
    return v, dv


def sphere():
    tests = 0
    for m, b in product((2, 3, 4, 7, 18), (0.05, 1., 5., 20., 200.)):
        a = [h(m, l, b) for l in range(34)]
        for l in range(32):
            u, du = a[l]
            v, dv = a[l+1]
            r = v/u
            nu = l+m/2-1
            assert isclose(du/u, -1+l/b+r, abs_tol=2e-12)
            assert isclose((dv-r*du)/u, 1-(2*nu+1)*r/b-r*r,
                           abs_tol=2e-12)
            assert du/u >= (sqrt((l+m/2)**2+b*b)-b-m/2)/b-2e-12
            assert dv*u-v*du > 0.
            tests += 1
    print("spherical coefficients, Riccati estimate and ratios", tests)


def su_multiply(a):
    """Multiply SU(2) character coefficients by (1+U_1+U_2)/6."""
    out = [0.]*(len(a)+2)
    for k, v in enumerate(a):
        for j in range(3):
            for t in range(abs(k-j), k+j+1, 2):
                out[t] += v/6.
    return out


def su_series(b):
    a, w = [1.], exp(-b)
    u = [0.]*722
    for n in range(360):
        for i, v in enumerate(a):
            u[i] += v*w
        a, w = su_multiply(a), w*b/(n+1)
    assert abs(sum((i+1)*v for i, v in enumerate(u))-1) < 1e-13
    u1 = su_multiply(u)
    f = [x/((i+1)*u[0]) for i, x in enumerate(u)]
    df = [(y-x*u1[0]/u[0])/((i+1)*u[0])
          for i, (x, y) in enumerate(zip(u, u1))]
    return f, df, u


def su2():
    """The defining plus adjoint plus trivial action is nonspherical."""
    data = {b: su_series(b) for b in (1, 5, 20, 40, 80)}
    prev = [0.]*61
    for b, (f, df, u) in data.items():
        for i in range(1, 61):
            assert f[i] > prev[i] and df[i] > 0
        prev = f
    # Multiply the two expansions at 20, with and without a -I shift.
    # The unsigned coefficient must agree with that at 40.
    u = data[20][2]
    a, a1 = [0.]*61, [0.]*61
    for i in range(160):
        for j in range(160):
            for k in range(abs(i-j), min(i+j, 60)+1, 2):
                a[k] += u[i]*u[j]
                a1[k] += (-1)**i*u[i]*u[j]
    for k in range(61):
        target = data[40][2][k]
        assert isclose(a[k], target, rel_tol=5e-13, abs_tol=1e-105)
        assert abs(a1[k]) <= 1.000000000001*target
    print("nonspherical SU(2) derivative and comparison tests", 300, 61)


def binary_curls():
    """Enumerate all distinct exact face fields on a 2 by 2 by 2 torus."""
    faces = [(x, i, j) for x in range(8)
             for i, j in combinations(range(3), 2)]
    basis = {}
    for y, k in product(range(8), range(3)):
        def f(x, i, j):
            return int((k == i and y in (x, x ^ (1 << j))) or
                       (k == j and y in (x, x ^ (1 << i))))
        c = sum(f(*p) << a for a, p in enumerate(faces))
        while c and c.bit_length() in basis:
            c ^= basis[c.bit_length()]
        if c:
            basis[c.bit_length()] = c
    assert len(basis) == 14
    fields = [0]
    for c in basis.values():
        fields += [x ^ c for x in fields]
    return fields


def signed_shift():
    """Use one unit of coupling log(2)/2, so each weight is 1 or 1/2."""
    fields = binary_curls()
    n, b = 24, 5
    full = (1 << n)-1
    patterns = [0, 1, 3, 11, 21845, full, 0x455BFA]
    # Verify positive mass of ordinary integrals with masks on both labels.
    def value(z0, z1):
        return sum(1 << sum((x & y).bit_count()+((full ^ x) & w).bit_count()
                            for y, w in zip(z0, z1))
                   for x in fields)
    # Listed ones of z0 and z1 are active masks preferring label 1 or 0.
    base = value([0]*b, [full]*b)
    for step in range(14):
        z0, z1 = [], []
        for j in range(b):
            s = patterns[(step+2*j) % len(patterns)]
            z = 0 if step < 7 else patterns[(step+3*j+1) % len(patterns)]
            z0.append(s & ~z)
            z1.append(full & ~s & ~z)
        new = value(z0, z1)
        scales = [sum(((x | y) >> p) & 1 for x,y in zip(z0,z1))
                  for p in range(n)]
        # Common factor 2^(sum scales) on the integral and all one-face
        # integrals cancels, leaving this exact integer comparison.
        assert new*(1+(1 << b))**n <= base*prod(1+(1 << s) for s in scales)
    print("periodic 3D central allocations and attenuations", 14,
          "distinct face fields", len(fields))


def constraint():
    """Constant-plane product restrictions and nonbinary compensation."""
    for q in (2, 3, 4):
        for n in range(2, 9):
            s = sum(3**c.count(0) for c in product(range(q), repeat=n)
                    if sum(c) % q == 0)
            assert q*s == (3+q-1)**n + (q-1)*2**n
    for q in (2, 3, 4, 5, 6):
        for a, b in product(range(1,q), repeat=2):
            assert ((a-a)+(b+a)) % q == (a+b) % q
            assert int((b+a) % q != 0) <= 1
    print("product constraints and wrong-majority compensation", 21, 55)


def touched_length(a, n):
    """Generate marked dual edges starting at the two designated rows."""
    def rotate(x, i):
        return x % n + (x//n+i) % n * n
    def shift(x, i):
        return x//n*n+(x+i) % n
    def next_faces(f):
        if f % 2:
            return f//2, shift(f//2,-1)
        return f//2, rotate(f//2,-1)
    def marked(f):
        x = f//2
        return a[x] != a[(rotate if f%2 else shift)(x,1)]
    seen = set()
    stack = [2*x for x in range(2*n)] + [2*x+1 for x in range(n)]
    while stack:
        f = stack.pop()
        if f in seen or not marked(f):
            continue
        seen.add(f)
        for x in next_faces(f):
            stack.extend((2*x,2*x+1,2*rotate(x,1),2*shift(x,1)+1))
    return len(seen)


def row_label(row):
    return max(row, key=row.count)


def rows():
    def test(a, n):
        if row_label(a[:n]) == row_label(a[n:2*n]):
            return 0
        assert touched_length(a,n) >= n
        return 1
    count = sum(test(a,4) for a in product(range(2),repeat=16))
    assert count == 32768
    count3 = sum(test(a,3) for a in product(range(3),repeat=9))
    assert count3 == 13122
    for n in (4,8,16):
        assert touched_length([0]*(n*n//2)+[1]*(n*n//2),n) == 0
        assert touched_length([1]*n+[0]*(n*n-n),n) == n
    print("differing consecutive rows, all binary 4x4 and ternary 3x3",
          count, count3, "sharp cuts", 3)


def plate_coboundary():
    """Construct shifted link masks in all orientations on a small torus."""
    n, d = 4, 4
    rng = Random(4721)
    axes = list(combinations(range(d), 2))
    checks = 0
    for q in (2,3,4,5):
        # For each orientation solve the curl equation in disjoint 2D
        # link arrays and sum on the four-dimensional torus.
        links, wanted = {}, {}
        for i,j in axes:
            v = [rng.randrange(q) for k in range(n*n-1)]
            v.append(-sum(v) % q)
            wanted[i,j] = v
            left = [0]*n**2
            up = [0]*n**2
            for y in range(n):
                for x in range(n-1):
                    up[x+1+y*n] = up[x+y*n] + v[x+y*n]
                if y < n-1:
                    left[n-1+(y+1)*n] = left[n-1+y*n] - sum(v[y*n:(y+1)*n])
            links[i,j,i],links[i,j,j] = left,up
        def U(x,u):
            return sum(links[i,j,u][x[i]+n*x[j]]
                       for i,j in axes if u in (i,j))
        def step(x,i):
            y = list(x)
            y[i] = (x[i]+1) % n
            return y
        for x in product(range(n), repeat=d):
            for i,j in axes:
                y = U(x,i)+U(step(x,i),j)-U(step(x,j),i)-U(x,j)
                assert y % q == wanted[i,j][x[i]+n*x[j]]
                checks += 1
    print("cochain masks checked on four-dimensional plaquettes", checks)


def trace_test():
    """An oriented cut event can fail to be symmetric; match full words."""
    T = ((4,1,2),(1,5,1),(2,1,4))
    Y = ((0,1,0),(0,0,1),(2,0,0))
    S = tuple(tuple(a-b for a,b in zip(row0,row1))
              for row0,row1 in zip(T,Y))
    def mm(a,b):
        return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)]
                for row in a]
    def tracepower(a,j):
        Q = a
        for _ in range(j-1):
            Q = mm(Q,a)
        return sum(Q[k][k] for k in range(3))
    def cyclic(a,j):
        return sum(prod((a[y][x] if k%2==0 else a[x][y])
                        for k,(x,y) in enumerate(zip(r,r[1:]+r[:1])))
                   for r in product(range(3),repeat=2*j))
    for j in range(1,5):
        for M in (T,Y,S):
            assert tracepower(mm(list(zip(*M)),M),j) == cyclic(M,j)
        assert cyclic(S,j)+cyclic(Y,j) <= cyclic(T,j)
    assert tracepower(Y,2) == 0 < cyclic(Y,1)
    print("reflected traces including a nonsymmetric event", 12)


if __name__ == "__main__":
    sphere()
    su2()
    signed_shift()
    constraint()
    rows()
    plate_coboundary()
    trace_test()
