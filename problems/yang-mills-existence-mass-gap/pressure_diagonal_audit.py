"""Exact repeated-density and kernel controls for periodic-pressure.tex."""
from fractions import Fraction as Q
from itertools import product


def words(n):
    return list(product(range(2), repeat=n))


def root_upper(x, n):
    lo, hi = Q(0), max(Q(1), x)
    for _ in range(72):
        mid = (lo+hi)/2
        if mid**n < x:
            lo = mid
        else:
            hi = mid
    return hi


def restrictions(m, scale):
    # Each mark walk observes x_i and the integrating bit y_i.
    # It may have at most one hit until i has been processed.
    # After summing y_i, an unrelaxed x_i=1 costs a factor scale
    # relative to its full possible weight. No division by good mass.
    d = Q(1, 10**6)
    p = [Q(2+i, 5+i) for i in range(m)]
    w = {}
    for x in words(m):
        a = 1+d*sum(x[i]*x[(i+1)%m] for i in range(m))
        for u, v in zip(x, p):
            a *= 2*(v if u else 1-v)
        w[x] = a
    norm = sum(w.values())/2**m
    w = {x: a/norm for x, a in w.items()}
    table = []
    for j in range(m+1):
        q = {u: Q(0) for u in words(m-j)}
        for x, a in w.items():
            q[x[j:]] += a*scale**sum(x[j:])/2**j
        table.append(q)
    loss = 1+d*m
    assert table[-1][()] == 1
    count = 0
    for j in range(m):
        ulist = words(m-j-1)
        relaxed = {}
        for a, u in product([0, 1], ulist):
            relaxed[a, u] = sum(w[v+(a,)+u]*scale**sum(u)
                                for v in words(j))/2**j
        for u in ulist:
            assert (relaxed[0, u]+relaxed[1, u])/2 == table[j+1][u]
        for a, b, u, v in product([0, 1], [0, 1], ulist, ulist):
            lhs = table[j][(a,)+u]*table[j][(b,)+v]
            rhs = loss**2 * relaxed[b, u]*relaxed[a, v]
            assert lhs <= rhs
            count += 1
    upper = sum(root_upper(table[0][(a,)*m], m) for a in (0, 1))/2
    assert upper <= loss
    return count


def mult(a, b):
    return [[sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)]
            for i in range(2)]


def trace(a):
    return a[0][0]+a[1][1]


def repeat(a, n):
    out = [[1, 0], [0, 1]]
    for _ in range(n):
        out = mult(out, a)
    return out


def winding():
    # Positive likelihood weights on a ring of independent binary tags.
    # A deterministic bond gives rank one and breaks winding.
    r = [[Q(1, 2), Q(1, 2)], [Q(1, 2), Q(1, 2)]]
    u = [[Q(3, 4), Q(1, 4)], [Q(1, 4), Q(3, 4)]]
    tested = 0
    for bits in words(6):
        a = repeat(r, 0)
        for bit in bits:
            a = mult(a, u if bit else r)
        for n in (2, 3, 4):
            assert (trace(repeat(a, n)) == trace(a)**n) == (0 in bits)
            tested += 1
    # Two original walks each have one mark. A root-only swap can
    # require the local threshold to be doubled.
    first, second = (0, 1), (1, 0)
    assert sum(first) < 2 and sum(second) < 2
    assert sum((second[0], first[1])) == 2
    return tested


if __name__ == "__main__":
    c = sum(restrictions(m, scale) for m in (1, 2, 3, 4, 5)
            for scale in (Q(0), Q(1, 10**10), Q(1, 2), Q(1)))
    print("Exact crossed sections", c)
    print("Repeated tag tests including winding counterexamples", winding())
