"""Exact three-region test of repaired reads, overlap cancellation and joins."""
from fractions import Fraction as Q
from itertools import product

A, B, C = 1, 2, 4
ALL = A | B | C


def parts(mask):
    if not mask:
        yield ()
        return
    first = mask & -mask
    for u in range(1, mask+1):
        if u & first and (u & mask) == u:
            for tail in parts(mask ^ u):
                yield (u, *tail)


def mult(k, pi):
    x = Q(1)
    for u in pi:
        x *= k[u]
    return x


def connected(pi, tau, mask):
    seen = mask & -mask
    old = 0
    while seen != old:
        old = seen
        for u in pi + tau:
            if u & seen:
                seen |= u
    return seen == mask


def cumulants(g):
    k = {0: 0}
    for mask in range(1, ALL+1):
        k[mask] = g[mask] - sum(mult(k, pi) for pi in parts(mask)
                                if len(pi) > 1)
    return k


def gas(mask, i, j, eps):
    # A never supplies a flag. B and C, when kept, supply one flag each.
    # Their two 'extra' terms overlap at a nonflag site. The extra
    # C term also reads A, with a different repair if A is deleted.
    x = (4 if mask & A else 2) + i
    z = eps * (x + 2 + j)
    s = Q(1, 32)
    bs = [(s, 0), (s, 1)] if mask & B else [(1, 0)]
    cs = [(s, 0), (-s*(1-z), 1)] if mask & C else [(1, 0)]
    out = sum(p*q for (p, f), (q, g) in product(bs, cs) if not f*g)
    assert out > 0
    if mask & C and mask & B:
        assert out == s*s*(1+z)
    return out



def check(n):
    eps = Q(1, 2**n)
    m = range(ALL+1)
    g = {(i, j): {u: gas(u, i, j, eps) for u in m}
         for i, j in product(range(2), repeat=2)}
    k = {ij: cumulants(v) for ij, v in g.items()}
    p = [{u: g[(0, t)][u]*g[(1, 1-t)][u] for u in m} for t in range(2)]
    kp = [cumulants(h) for h in p]
    for t in range(2):
        for mask in range(1, ALL+1):
            w = sum(mult(k[0, t], pi)*mult(k[1, 1-t], tau)
                    for pi, tau in product(parts(mask), repeat=2)
                    if connected(pi, tau, mask))
            assert kp[t][mask] == w
    # Imposing incidence at A would wrongly delete these contributions.
    assert k[0, 0][C] != k[1, 0][C]
    assert kp[0][C] != kp[1][C]
    for f, h in [(p[0], p[1]), (p[1], p[0]),
                 (g[0, 0], g[1, 0]), (g[1, 0], g[0, 0])]:
        x, y = cumulants(f), cumulants(h)
        delta = {u: x[u]-y[u] for u in m}
        for mask in m:
            rhs = sum(sum(mult(delta, pi) for pi in parts(v))*h[mask ^ v]
                      for v in m if v & mask == v)
            assert rhs == f[mask]


if __name__ == "__main__":
    for exponent in range(4, 61):
        check(exponent)
    print("57 signed three-region models passed")
