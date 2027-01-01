"""Rational checks of the three-edge estimate and the two projections.

These inputs exercise the identities on ordered gaps, independently of
whether those gaps occur on a constant-inertia trajectory. No ODE is solved.
Python 3.10+ and the standard library suffice.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb


def factor(x, y):
    assert min(x, y) > 0 and x+y <= 1
    s, h = x+y, x-y
    # A nonnegative polynomial identity giving the constant 28.
    lhs = 4*(x**3*(1+y*y-x*x)+y**3*(1+x*x-y*y)-16*x**3*y**3)
    rhs = (s**3+3*s*h*h)*(1-s*s)+(s*s-h*h)*(
        s**3*(1-s)+s*h*h+h*h*(2*s*s-h*h))
    assert lhs == rhs >= 0
    return 2*(1/y**3-1)/(1+x*x-y*y)+2*(1/x**3-1)/(1+y*y-x*x)


def check(s, m):
    n = len(s)
    labels = range(n)
    assert len(m) == n and all(x > 0 for x in m)
    m = [Q(x, sum(m)) for x in m]
    edges = list(combinations(labels, 2))
    p, q = [x*x for x in s], [-1/(x*x) for x in s]
    for v in (p, q):
        center = sum(x*y for x, y in zip(v, m))
        v[:] = [x-center for x in v]
    # p = s^2 and q = -1/s^2 before centering ensure rational square roots.
    w, r, P, T = {}, {}, {}, {}
    for i, j in edges:
        w[i, j] = m[i]*m[j]
        r[i, j] = (s[j]-s[i])*(s[j]+s[i])/(s[i]*s[j])
        P[i, j] = p[j]-p[i]
        T[i, j] = q[j]-q[i]
        assert r[i, j] > 0 and P[i, j]*T[i, j] == r[i, j]**2

    def acc(v):
        return [sum(m[j]*(v[i]-v[j])/r[min(i, j), max(i, j)]**3
                    for j in labels if j != i) for i in labels]

    def dot(v, u):
        return sum(x*y*z for x, y, z in zip(m, v, u))

    ap, aq = acc(p), acc(q)
    direct, grouped = {}, dict.fromkeys(edges, Q(0))
    for i, j in edges:
        direct[i, j] = w[i, j]*((ap[j]-ap[i])*T[i, j]-(aq[j]-aq[i])*P[i, j])/2
    triples = Q(0)
    for i, j, k in combinations(labels, 3):
        u, v, l = (i, j), (j, k), (i, k)
        z = (P[u]*T[v]-P[v]*T[u])/2
        assert z == (P[u]*T[l]-P[l]*T[u])/2 == (P[l]*T[v]-P[v]*T[l])/2
        mass = m[i]*m[j]*m[k]
        triples += mass*z*z
        a, b = r[u]/r[l], r[v]/r[l]
        assert factor(a, b) >= 28
        # In the hyperbolic identities cosh differences are rational here.
        assert 2*a*(P[u]*T[l]+P[l]*T[u])/(2*r[u]*r[l]) == 1+a*a-b*b
        assert 2*b*(P[l]*T[v]+P[v]*T[l])/(2*r[l]*r[v]) == 1+b*b-a*a
        h = mass*z*(1/r[v]**3-1/r[l]**3)
        g = mass*z*(1/r[u]**3-1/r[l]**3)
        grouped[u] += h
        grouped[v] -= g
        grouped[l] += g-h

    assert direct == grouped and sum(direct.values()) == 0
    edge_pairs = sum(w[e]*w[f]*(P[e]*T[f]-P[f]*T[e])**2/4
                     for e, f in combinations(edges, 2))
    assert triples == edge_pairs == (dot(p, p)*dot(q, q)-dot(p, q)**2)/4

    U = sum(w[e]/r[e] for e in edges)
    for b in (list(labels), list(s)):
        gap = {(i, j): b[j]-b[i] for i, j in edges}
        S1 = sum(w[e]*gap[e] for e in edges)
        S2 = sum(w[e]/gap[e] for e in edges)
        mid = sum(w[e]*gap[e]/r[e]**2 for e in edges)
        assert dot(ap, b) == sum(w[e]*gap[e]*P[e]/r[e]**3 for e in edges)
        assert dot(aq, b) == sum(w[e]*gap[e]*T[e]/r[e]**3 for e in edges)
        assert dot(ap, b)*dot(aq, b) >= mid**2 >= U**4/S2**2
        assert dot(p, b)*dot(q, b) <= S1**2*r[0, n-1]**2
        assert dot(ap, b)*dot(aq, b)*S1**2*S2**2*r[0, n-1]**2 >= U**4*dot(p, b)*dot(q, b)
    return comb(n, 3)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert factor(Q(1, 2), Q(1, 2)) == 28
    assert factor(Q(999999, 2000000), Q(999999, 2000000)) < Q(28001, 1000)
    print("PASS 28 at the boundary, 28.001 already fails in the interior")
    count, triples = 0, 0
    for n in range(2, 13):
        for s, m in [
            ([Q(i+1) for i in range(n)], [1]*n),
            ([Q(3, 2)**i for i in range(n)], [10**(2*i) for i in range(n)]),
            ([Q(20+i, 20) for i in range(n)], [1+(j*j)%7 for j in range(n)]),
        ]:
            triples += check(s, m)
            count += 1
    print("PASS", count, "ordered systems,", triples, "triples, two projections per system")
