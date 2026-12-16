"""Bernoulli representations and longitudinal controls for weighted Hermites."""
from fractions import Fraction as F
from itertools import product
from math import prod


def check(rs, seed):
    # Label the degenerate modes by their coordinate; successive
    # occurrences of each correlation use one symmetric group.
    n = len(rs)
    a = [1-r*r for r in rs]
    states = list(product((0, 1), repeat=n))
    p = {b: prod(a[i] if x else rs[i]**2 for i, x in enumerate(b))
         for b in states}
    val = {b: sum(x/r for x, r in zip(b, rs)) for b in states}
    r = prod(rs)
    d = sum(t/y for t, y in zip(a, rs))
    assert sum(p.values()) == 1
    assert sum(p[b]*val[b] for b in states) == d
    assert d*r <= 1-r*r
    raw = {b: sum((1+t+seed)**2 * x for x, t in zip(b, rs))**2
           for b in states}
    c = sum(p[b]*raw[b] for b in states)/(1-r*r)
    f = {b: raw[b]-c if any(b) else F(0) for b in states}
    assert sum(p[b]*f[b] for b in states) == 0

    def quantities(g):
        norm = sum(p[b]*g[b]**2 for b in states)
        grad = sum(p[b]*val[b]*g[b]**2 for b in states)
        projection = sum(sum(p[b]*b[i]*g[b] for b in states)**2/(a[i]*rs[i])
                         for i in range(n))
        return norm, grad, projection

    norm, grad, t2 = quantities(f)
    w2 = grad-t2
    assert t2 <= max(rs)*norm
    assert w2 >= sum(p[b]*(val[b]-1)*f[b]**2 for b in states if any(b))
    mixed = sum(p[b]*val[b]*f[b] for b in states)
    assert mixed**2 <= (d-1+r*r)*w2 <= (1-r)*d*w2
    single = {b: f[b] if sum(b)==1 else F(0) for b in states}
    _, g, t = quantities(single)
    assert g-t == sum(p[b]*f[b]**2*(1-(r/rs[b.index(1)])**2)/rs[b.index(1)]
                      for b in states if sum(b)==1)
    assert 8*w2 >= (1-r)*norm
    return int(mixed != 0)


if __name__ == "__main__":
    count = strict = 0
    for r, s in ((F(2, 3), F(1, 5)), (F(7, 8), F(15, 16)), (F(21, 22), F(21, 22))):
        for a in range(1, 4):
            for b in range(3):
                for seed in range(3):
                    strict += check([r]*a+[s]*b, seed)
                    count += 1
    print("Bernoulli tables:", count, "nonzero longitudinal projections:", strict)
