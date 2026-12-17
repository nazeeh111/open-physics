#!/usr/bin/env python3
"""Independent finite checks for Quantum measurements on growing regions.

Pure Python. Every arithmetic equality here uses integers or fractions.
These tests do not compute a continuum mass.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def shift(x, i, r=1):
    return x[:i] + (x[i]+r,) + x[i+1:]


def sample(x, i, seed):
    v = sum((j+3)**2*(z+1)**2 for j, z in enumerate(x))
    return F(((v+i*19+seed)**3 + 11*v*(i+1)) % 43 - 21, seed+1)


def solve(a, b):
    """Exact elimination with several RHS columns and positive pivots."""
    m = len(a)
    t = [[F(v) for v in r+q] for r, q in zip(a, b)]
    for i in range(m):
        pivot = t[i][i]
        assert pivot > 0
        t[i] = [v/pivot for v in t[i]]
        for j in range(m):
            if i != j and (u := t[j][i]):
                t[j] = [v-u*w for v, w in zip(t[j], t[i])]
    return [row[m:] for row in t]


def faces_at(x, n, d):
    return combinations([i for i in range(d) if x[i] < n], 2)


def incidence(x, i, j):
    return (((x, i), 1), ((shift(x, i), j), 1),
            ((shift(x, j), i), -1), ((x, j), -1))


def curl(edge, face):
    return sum(edge[e]*sign for e, sign in incidence(*face))


def codifferential(edges, face):
    ans = dict.fromkeys(edges, F(0))
    for f, v in face.items():
        for e, sign in incidence(*f):
            ans[e] += sign*v
    return ans


def mixed(n):
    """Solve scalar path/Dirichlet systems. Check with raw cubical incidence."""
    directions = range(4)
    points = list(product(range(n+1), repeat=4))
    edges = [(x, i) for x in points for i in directions if x[i] < n]
    faces = [(x, i, j) for x in points for i, j in faces_at(x, n, 4)]
    wall = {(x, i): sample(x, i, 4) for x, i in edges
            if any(x[j] in (0, n) for j in directions if i != j)}
    v = dict(wall)
    psi = dict.fromkeys(wall, 0)
    delta = {f: F(int(f == ((0, 1, 1, 1), 0, 1))) for f in faces}
    load = codifferential(edges, delta)
    residuals = []
    for i in directions:
        rows = [x for x, j in edges if j == i and (x, i) not in wall]
        assert len(rows) == n*(n-1)**3
        amat, bmat = [], []
        for x in rows:
            row = dict.fromkeys(rows, 0)
            b = F(0)
            for j, sign in product(directions, (-1, 1)):
                z = shift(x, j, sign)
                if i == j and not 0 <= z[i] < n:
                    p = x if sign < 0 else shift(x, i)
                    # Lower source is minus the tangential divergence.
                    b += sign*sum(wall[shift(p, k, -1), k] - wall[p, k]
                                  for k in directions if k != i)
                    continue
                row[x] += 1
                if z in row:
                    row[z] -= 1
                else:
                    b += wall[z, i]
            amat.append(list(row.values()))
            bmat.append([b, load[x, i]])
        assert list(map(list, zip(*amat))) == amat
        sol = solve(amat, bmat)
        for x, (u, z) in zip(rows, sol):
            v[x, i], psi[x, i] = u, z
        # Reflection periods are 2n. Even at i = -1/2 and n-1/2,
        # odd at the transverse endpoints.
        def reflect(p):
            z, sign = [], 1
            for j, c in enumerate(p):
                a = c % (2*n)
                if i == j:
                    z.append(min(a, 2*n-1-a))
                elif a in (0, n):
                    return None, 0
                elif a > n:
                    z.append(2*n-a)
                    sign *= -1
                else:
                    z.append(a)
            return tuple(z), sign

        def val(p, field=psi, axis=i):
            z, sign = reflect(p)
            return sign*field[z, axis] if sign else 0

        for p in product(range(2*n), repeat=4):
            lap = 8*val(p) - sum(val(shift(p, j, r))
                                 for j, r in product(directions, (-1, 1)))
            assert lap == val(p, load)
            residuals.append(lap - val(p, load))
    assert len(v) == len(edges)
    for x in product(range(1, n), repeat=4):
        for field in (v, psi):
            assert sum(field[shift(x, j, -1), j] - field[x, j]
                       for j in directions) == 0
    f = {a: curl(v, a) for a in faces}
    g = {a: delta[a]-curl(psi, a) for a in faces}
    for field in (f, g):
        deriv = codifferential(edges, field)
        assert all(deriv[e] == 0 for e in edges if e not in wall)
    bg = codifferential(edges, g)
    assert sum(f[a]*delta[a] for a in faces) == sum(wall[e]*bg[e] for e in wall)
    assert sum(g[a]*curl(psi, a) for a in faces) == 0
    print("width", n, "free edges", len(v)-len(wall), "faces", len(faces),
          "reflected equations", len(residuals), "wall pairing", sum(wall[e]*bg[e] for e in wall))


def dual(n):
    """Build a closed form from an independent one-form, recover a primitive."""
    p = list(product(range(n+1), repeat=3))
    v = {(x, i): sample(x, i, 5) for x in p for i in range(3) if x[i] < n}
    b = {f: curl(v, f) for f in ((x, i, j) for x in p for i, j in faces_at(x, n, 3))}
    a = {}
    for x, i in v:
        u, w, z = x
        a[x, i] = 0 if i == 0 else sum(b[(t, w, z), 0, i] for t in range(u))
        if i == 2:
            a[x, i] += sum(b[(0, t, z), 1, 2] for t in range(w))
    assert all(curl(a, f) == b[f] for f in b)
    # Compare integration by parts in space and time using an independent
    # temporal potential and a nonconstant cutoff. No periodic summation.
    edge = codifferential(v, b)
    q = [{e: sample(*e, t+6) for e in v} for t in range(n+1)]
    before = sum(edge[e]*q[0][e] for e in v)
    assert before != 0
    after = F(0)
    for t in range(n):
        eta = F(n-t, n)
        u = {x: sample(x, 3, t+9) for x in p}
        for e in edge:
            x, i = e
            after += eta*edge[e]*(q[t][e]-q[t+1][e]+u[shift(x, i)]-u[x])
        after += sum(b[f]*curl(q[t+1], f) for f in b)/n
    assert before == after
    print("dual width", n, "faces", len(b), "temporal telescoping", before)

def mm(a, b):
    return tuple(a[i] for i in b)


def inv(a):
    return tuple(a.index(i) for i in range(len(a)))


def rectangles(u, v):
    """Check the prefix sweep in a noncommutative group, and two summations."""
    ident = (0, 1, 2, 3)
    gens = ((1, 2, 3, 0), (1, 0, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3))
    assert mm(gens[0], gens[1]) != mm(gens[1], gens[0])

    def path(s):
        x, y, g = 0, 0, ident
        for c in s:
            i = (2*x + y*x + (y+2)*(c == "N") + 1) % len(gens)
            g = mm(g, gens[i])
            x, y = x+(c == "E"), y+(c == "N")
        return g

    z = ident
    prev = path("E"*u + "N"*v)
    seen = set()
    for a in range(v):
        for j in range(u):
            pre = "N"*a+"E"*(u-j-1)
            tail = "E"*j+"N"*(v-1-a)
            assert path(pre+"EN"+tail) == prev
            nxt = path(pre+"NE"+tail)
            face = mm(prev, inv(nxt))
            assert face == mm(path(pre+"EN"), inv(path(pre+"NE")))
            z = mm(z, face)
            seen.add((u-j-1, a))
            prev = nxt
            assert z == mm(path("E"*u+"N"*v), inv(nxt))
    assert prev == path("N"*v + "E"*u)
    assert len(seen) == u*v

    def g(i, j):
        return sample((i, j), 1, 3) if i < u and j < v else 0

    h = {(i, j): sample((i, j), 2, 3) for i, j in seen}
    rhs = F(0)
    for i, j in seen:
        weight = g(i, j)-g(i+1, j)-g(i, j+1)+g(i+1, j+1)
        rhs += weight*sum(h[x, y] for x in range(i+1) for y in range(j+1))
    assert sum(g(*x)*h[x] for x in h) == rhs
    return len(seen)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def mv(a, x):
    return [dot(r, x) for r in a]


def sub(x, y):
    return [a-b for a, b in zip(x, y, strict=True)]


def seam():
    h = [[7, -1, 2, -1], [-1, 5, 1, 1], [2, 1, 5, 2], [-1, 1, 2, 8]]
    a = [row[:2] for row in h[:2]]
    p = [F(3, 4), -2, F(-1, 3), 6]
    m = [F(1, 2), -2, F(5, 3), F(-3, 7)]
    b, c = [[q+s*r for q, r in zip(mv(h, m), p)] for s in (1, -1)]
    v = [u[0] for u in solve(a, [[q] for q in p[:2]])] + [0, 0]
    iv = [u[0] for u in solve(h, [[q] for q in mv(h, v)])]
    ell = mv(h, v)
    assert ell[:2] == p[:2] and ell[2:] != p[2:]
    assert dot(ell, iv) == dot(v, p) > 0

    def exponent(x):
        return -F(1, 2)*dot(x, mv(h, x))

    count = 0
    for i in range(41):
        x = [sample((i,), j, 7) for j in range(4)]
        y = [sample((i,), j, 8) for j in range(2)] + x[2:]
        lhs = exponent(x)+dot(b, x)+exponent(y)+dot(c, y)
        rhs = (exponent(sub(x, m))+exponent(sub(y, m)) +
               dot(ell, sub(x, y)) - 2*exponent(m))
        assert lhs == rhs
        count += 1
    print("seam exponents", count, "squared tilt", dot(ell, iv))
    # Diagonal half-turns are a subgroup of rotations in the adjoint of SU(2).
    rotations = [g for g in product((-1, 1), repeat=3) if prod(g) == 1]
    functions = [[sample((i,), j, 2) for i in range(3)] for j in range(10)]
    first = [sum(dot(r, v) for v in functions) for r in rotations]
    assert sum(first) == 0 and sum(x*x for x in first) > 0
    print("color rotations", len(rotations), "linear sum", sum(first))


def profiles():
    count = 0
    for a, b in product(range(1, 9), repeat=2):
        for j in range(1, 10):
            k = F(j, 4)
            if k*k > a*b:
                continue
            d1 = (1+2*a)*(1+2*b)
            d2 = d1-4*k*k
            assert d1 > d2 >= 1
            for colors in (2, 4, 6, 8):
                c = colors//2
                weight = F(1, d2)**c - F(1, d1)**c
                assert weight >= 4*k*k/(d1**c*d2)
                count += 1
    print("determinant weight tests in even dimensions", count)
    count = 0
    for n in range(1, 8):
        for e in product((F(0), F(1, 10), F(1, 4)), repeat=n):
            assert prod(1+x for x in e) - 1 <= sum((1+x)**n-1 for x in e)/n
            count += 1
    print("one active cube inequalities", count)
    for N in range(2, 16):
        R, S = N**6, N**8
        assert R**4 == S**3 and R**2 * S * N**4 == R**4
        for r in (1, max(1, R//960), max(1, R//20)):
            L = (1+N)**6
            B = max(R**6, F(N**57 * L, r**4))
            error = N**33*L/B + F(1, R**6)
            assert error <= 2*F(r, R)**4
            if r*960 <= R:
                assert 20*r <= R//24 and 10*(R//24) <= (R+1)//2
                assert R//3 <= R-(R+1)//2
    print("scale tests", (16-2)*3)


if __name__ == "__main__":
    for width in (2, 3):
        mixed(width)
    for width in (2, 4, 7):
        dual(width)
    print("prefix faces", sum(rectangles(i, j) for i, j in product(range(1, 9), repeat=2)))
    seam()
    profiles()
