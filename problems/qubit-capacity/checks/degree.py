"""Rational isolation of five thresholds in the polynomial comparison.

The tables specify minors, not floating-point optima. Each threshold is
the unique zero between the stated endpoints of a decreasing rational
function. The signs of all inactive constraints hold on that entire box.
"""
from fractions import Fraction as Q
from math import lcm

if not __debug__:
    raise RuntimeError("run with assertions enabled")

# Each integer 10*i+j specifies the monomial x^i y^j.
# Record the free moments, active rows, one additional row and a lower endpoint.
MINORS = [
    ([10], [10], 1, "0.70710678118"),
    ([10], [10], 2, "0.68166668748"),
    ([21, 10, 11], [10, 2, 21], 3, "0.67630685824"),
    ([30, 40, 11, 10, 22, 21], [10, 2, 3, 21, 13, 31], 4, "0.67535850033"),
    ([40, 21, 32, 30, 11, 10, 22, 3, 12],
     [10, 2, 21, 13, 22, 5, 14, 32, 41], 23, "0.67465645596"),
]


def add(p, q, scale=1):
    out = p.copy()
    for m, v in q.items():
        out[m] = out.get(m, Q(0)) + scale*v
    return {m: v for m, v in out.items() if v}


def times(p, q):
    out = {}
    for m, v in q.items():
        out = add(out, {k+m: v*x for k, x in p.items()})
    return out


def transformed(d):
    rows = {0: {0: Q(1)}}
    u = {0: Q(-4, 3), 10: Q(-1, 3), 1: Q(4, 3)}
    v = {0: Q(2, 3), 10: Q(2, 3), 1: Q(1, 3)}
    for k in range(1, d+1):
        for i in range(k+1):
            m = 10*i + k-i
            rows[m] = times(rows[m-(10 if i else 1)], u if i else v)
    for m, row in rows.items():
        p = {}
        for j, c in row.items():
            p = add(p, rows[j], c)
        assert p == {m: 1}
    return rows


def eliminate(mat, rhs):
    """Solve over the rationals with polynomial right-hand sides."""
    n = len(mat)
    for i in range(n):
        j = next(j for j in range(i, n) if mat[j][i])
        mat[i], mat[j] = mat[j], mat[i]
        rhs[i], rhs[j] = rhs[j], rhs[i]
        a = mat[i][i]
        mat[i] = [x/a for x in mat[i]]
        rhs[i] = {m: x/a for m, x in rhs[i].items()}
        for j in range(n):
            if j != i:
                b = mat[j][i]
                mat[j] = [x-b*y for x, y in zip(mat[j], mat[i])]
                rhs[j] = add(rhs[j], rhs[i], -b)
    return rhs


def monomial(m, t):
    a = (1+2*t-3*t*t)/(3*t*t)
    b = (1-t)/(3*t*t)
    i, j = divmod(m, 10)
    return a**i * b**j


def lower(p, lo, hi):
    return sum(x*monomial(m, hi if x > 0 else lo) for m, x in p.items())


def verify(d, cols, active, extra, left):
    lo = Q(left)
    hi = lo + Q(1, 10**11)
    rows = transformed(d)
    keys = sorted(set(rows) - {0})
    rhs = {m: add(rows[m], {m: Q(1)}) for m in keys}
    mat = [[rows[m].get(j, Q(0)) for j in cols] for m in active]
    free = eliminate(mat, [rhs[m] for m in active])
    residuals = {}
    for m in keys:
        residual = rhs[m]
        for j, polynomial in zip(cols, free):
            residual = add(residual, polynomial, -rows[m].get(j, Q(0)))
        residuals[m] = residual
    assert all(not residuals[m] for m in active)
    assert all(lower(p, lo, hi) > 0 for p in free)
    assert all(lower(residuals[m], lo, hi) > 0
               for m in keys if m not in active and m != extra)
    # Recover the polynomial giving the upper obstruction.
    mat = [[rows[m].get(j, Q(0)) for m in active] for j in cols]
    coeff = eliminate(mat, [{0: -rows[extra].get(j, Q(0))} for j in cols])
    f = {m: p.get(0, Q(0)) for m, p in zip(active, coeff)}
    f[extra] = Q(1)
    bar = {}
    for m, x in f.items():
        bar = add(bar, rows[m], x)
    assert all(x >= 0 for x in f.values())
    assert all(x >= 0 for m, x in bar.items() if m)
    g = add(f, bar)
    assert g == residuals[extra] and g[0] < 0
    assert lower(g, lo, lo) > 0 > lower(g, hi, hi)
    if d == 4:
        assert Q(10127, 15000) < lo
    if d == 5:
        assert hi < Q(10127, 15000)
    scale = lcm(*(x.denominator for x in g.values()))
    print(f"degree {d}, lower endpoint {left}, width 1e-11")
    print("sign polynomial", {m: int(scale*g[m]) for m in sorted(g)})


if __name__ == "__main__":
    for degree, record in enumerate(MINORS, 1):
        verify(degree, *record)
