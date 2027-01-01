"""Finite instances of the exclusions in five.md, using only integers.

Each label has a positive integer mass m_i. The supplied list g gives
the coefficients of the affine relation. The test is sufficient only.
An assertion failure is inconclusive. It is not a counterexample.
"""

from itertools import combinations, product
from math import isqrt


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))


# For p = 11 mod 12 every element has a unique cube root in F_p. All
# square and cube roots of base elements lie in F_p[i], with i^2 = -1.
P = next(p for p in range(10**8 + 7, 10**8 + 1000, 12) if prime(p))
assert P % 12 == 11
V = range(5)
EDGES = tuple(combinations(V, 2))
EYE = [[int(i == j) for j in V] for i in V]


def inv(a):
    return pow(a, -1, P)


def qmul(x, y):
    a, b = x
    c, d = y
    return (a*c-b*d) % P, (a*d+b*c) % P


def roots(a, n):
    a %= P
    assert a != 0
    if n == 2:
        b = pow(a, (P+1)//4, P)
        z = (b, 0) if b*b % P == a else (0, b)
        values = [z, (-z[0] % P, -z[1] % P)]
    else:
        assert n == 3
        omega = qmul(roots(-3, 2)[0], (inv(2), 0))
        omega = ((omega[0]-inv(2)) % P, omega[1])
        z = (pow(a, pow(3, -1, P-1), P), 0)
        values = [z, qmul(z, omega), qmul(z, qmul(omega, omega))]
    assert len(set(values)) == n
    for z in values:
        w = (1, 0)
        for _ in range(n):
            w = qmul(w, z)
        assert w == (a, 0)
    return values


def no_cancellation(powers, n):
    # A common root of unity sets the first choice, so vary just the rest.
    r = [roots(x, n) for x in powers]
    for others in product(*r[1:]):
        terms = [r[0][0], *others]
        assert any(sum(col) % P for col in zip(*terms)), (powers, n)


def reduce_rows(rows):
    z = [[x % P for x in row] for row in rows]
    pivots = []
    for j in range(len(z[0])):
        a = len(pivots)
        i = next((i for i in range(a, len(z)) if z[i][j]), None)
        if i is None:
            continue
        z[a], z[i] = z[i], z[a]
        z[a] = [x*inv(z[a][j]) % P for x in z[a]]
        for i in range(len(z)):
            if i != a:
                c = z[i][j]
                z[i] = [(x-c*y) % P for x, y in zip(z[i], z[a])]
        pivots.append(j)
    return pivots, z


def mat(f):
    return [[f(i, j) % P for j in V] for i in V]


def mul(a, b):
    return mat(lambda i, j: sum(a[i][k]*b[k][j] for k in V))


def trace(a):
    return sum(a[i][i] for i in V) % P


def constraints(g, m):
    # The matrix S of squared measurements is hollow, Sg is constant
    # and its weighted trace is zero. Return equations in the ten edges.
    acts = [[g[i] if j == k else g[j] if i == k else 0 for i, j in EDGES]
            for k in V]
    rows = [[x-y for x, y in zip(line, acts[-1])] for line in acts[:-1]]
    rows.append([m[i]*m[j] for i, j in EDGES])
    return rows


def forms(rows, support):
    data = list(rows)
    data.extend([int(e == f) for f in EDGES] for e in support)
    return reduce_rows(data)


def orientation(support):
    # Directed cycle (if present), or an undirected tree on all labels.
    labels = sorted(set(i for e in support for i in e))
    if len(labels) == 5:
        return list(support), 1
    seq = [labels[0]]
    while len(seq) < len(labels):
        v = next(i for i in labels if i not in seq and
                 tuple(sorted((i, seq[-1]))) in support)
        seq.append(v)
    cycle = list(zip(seq, seq[1:]+seq[:1]))
    assert set(tuple(sorted(e)) for e in cycle) == set(support)
    return cycle, 0


def weights(g, h, support):
    edges, eigenvalue = orientation(support)
    out = {}
    for i, j in edges:
        numerator = 1
        if eigenvalue:
            side = {i}
            for _ in V:
                for u, v in support:
                    if (u, v) != (i, j) and (u in side or v in side):
                        side.update((u, v))
            assert j not in side
            numerator = sum(g[k] for k in side)
        out[i, j] = numerator*inv(h[i]-h[j]) % P
        assert out[i, j] != 0
    return out, eigenvalue


def four_test(m, h, pivots, z, lam, eigenvalue):
    assert len(pivots) == 9
    f, = set(range(10))-set(pivots)
    v = [0]*10
    v[f] = 1
    for k, i in enumerate(pivots):
        v[i] = -z[k][f] % P
    s = [[0]*5 for _ in V]
    for (i, j), a in zip(EDGES, v):
        s[i][j] = s[j][i] = a
    proj = mat(lambda i, j: EYE[i][j]-m[j]*inv(sum(m)))
    # On centered scalar lists, -2 times the Gram operator.
    c = mul(proj, mul(mat(lambda i, j: s[i][j]*m[j]), proj))
    assert len(reduce_rows(c)[0]) == 3 and not trace(c)
    a = [[0]*5 for _ in V]
    for (i, j), w in lam.items():
        for r, t in [(i, j), (j, i)]:
            b = w*inv(m[r]) % P
            a[r][r] = (a[r][r]+b) % P
            a[r][t] = -b % P
    assert all((sum(r*t for r,t in zip(row,h))-eigenvalue*h[i]) % P == 0
               for i, row in enumerate(a))
    assert mul(a, c) != mul(c, a) and not trace(mul(a, c))
    # Remove the constant direction and h from the five eigenvalues.
    p1 = trace(a)-eigenvalue
    a2 = mul(a, a)
    p2 = trace(a2)-eigenvalue**2
    p3 = trace(mul(a2, a))-eigenvalue**3
    b, d, e = -p1, (p1**2-p2)*inv(2), -(p1**3-3*p1*p2+2*p3)*inv(6)
    assert (b*b*d*d - 4*d**3 - 4*b**3*e - 27*e*e + 18*b*d*e) % P


def triangle_test(m, h, support):
    tri = set(i for e in support for i in e)
    l, r = sorted(set(V) - tri)
    mean = sum(m[i]*h[i] for i in tri)*inv(sum(m[i] for i in tri)) % P
    f = [(h[i]-mean) % P if i in tri else 0 for i in V]
    theta = sum(m[i]*f[i]**2 for i in V)*inv(sum(m[i]*h[i]**2 for i in V)) % P
    v = [(f[i]-theta*h[i]) % P for i in V]
    normal = [0]*5
    normal[l] = m[r]*h[r]
    normal[r] = -m[l]*h[l]
    squares = []
    for i, j in EDGES:
        if (i, j) not in support:
            dn = normal[i]-normal[j]
            dv = v[i]-v[j]
            z = m[i]*m[j]*(h[i]-h[j])*dn
            squares.append(z*z*inv((2*dn*dv)**3) % P)
    no_cancellation(squares, 2)


def check(m, g):
    assert all(x > 0 for x in m) and sum(g) == 0
    assert all(sum(t) % P for k in range(1, 5) for t in combinations(g, k))
    h = [x*inv(y) % P for x, y in zip(g, m)]
    assert len(set(h)) == 5
    rows = constraints(g, m)
    for graph in combinations(EDGES, 5):
        assert len(forms(rows, graph)[0]) == 10, graph
    triangles = [tuple(combinations(t, 2)) for t in combinations(V, 3)]
    other = [j for j in combinations(EDGES, 4) if not any(set(t) <= set(j) for t in triangles)]
    for support in triangles+other:
        lam, eigen = weights(g, h, support)
        no_cancellation([(m[i]*m[j])**2*w for (i, j), w in lam.items()], 3)
        if len(support) == 4:
            four_test(m, h, *forms(rows, support), lam, eigen)
        else:
            triangle_test(m, h, support)
    assert len(other) == 140
    print(f"PASS p={P}, m={m}, g={g}, 252 five-edge graphs, 140 four-edge graphs, 10 triangles")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable certificate assertions.")
    for masses in [(1, 1, 1, 1, 1), (2, 3, 5, 7, 11), (10000, 100, 7, 3, 1)]:
        check(masses, (13, 37, -71, 53, -32))
