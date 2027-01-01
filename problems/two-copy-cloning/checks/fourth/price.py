"""Certified brackets for the bounded matrix optimization in the unused rows.

Floating-point rotations only propose a rational multiplier and a majorant.
All returned bounds follow from the rational checks below. There is no call
to a numerical optimization package.
"""
from fractions import Fraction as Q
from math import hypot
from pathlib import Path
from runpy import run_path

lin = run_path(str(Path(__file__).with_name("linear.py")))
eye, transpose, prod, plus, scale, diag, require = (
    lin[x] for x in ("eye", "transpose", "prod", "plus", "scale", "diag", "require")
)


def definite(a):
    """Test strict positive definiteness by exact elimination."""
    if a != transpose(a):
        return False
    b = [row[:] for row in a]
    for k in range(len(b)):
        if b[k][k] <= 0:
            return False
        for i in range(k+1, len(b)):
            c = b[i][k]/b[k][k]
            for j in range(i, len(b)):
                b[i][j] -= c*b[k][j]
                b[j][i] = b[i][j]
    return True


def inverse(a):
    n = len(a)
    rows = [x+y for x, y in zip(a, eye(n), strict=True)]
    for i in range(n):
        p = rows[i][i]
        require(p > 0, "inverse needs a positive matrix")
        rows[i] = [x/p for x in rows[i]]
        for j in range(n):
            if i != j:
                c = rows[j][i]
                rows[j] = [x-c*y for x, y in zip(rows[j], rows[i])]
    return [row[n:] for row in rows]


def spectral(a, f):
    """Approximate a real symmetric matrix function by plane rotations."""
    n = len(a)
    v = [[float(i == j) for j in range(n)] for i in range(n)]
    z = [[float(y) for y in row] for row in a]
    for _ in range(32):
        done = True
        for i in range(n):
            for j in range(i+1, n):
                if abs(z[i][j]) < 2.e-16:
                    continue
                done = False
                d = (z[j][j]-z[i][i])/(2*z[i][j])
                t = (1 if d >= 0 else -1)/(abs(d)+hypot(1, d))
                c = 1/hypot(1, t)
                s = c*t
                z[i][i] -= t*z[i][j]
                z[j][j] += t*z[i][j]
                z[i][j] = z[j][i] = 0.
                for k in range(n):
                    x, y = v[k][i], v[k][j]
                    v[k][i], v[k][j] = c*x-s*y, s*x+c*y
                    if k != i and k != j:
                        x, y = z[k][i], z[k][j]
                        z[k][i] = z[i][k] = c*x-s*y
                        z[k][j] = z[j][k] = s*x+c*y
        if done:
            break
    values = [f(z[k][k]) for k in range(n)]
    return prod([[x*y for x, y in zip(row, values)] for row in v], transpose(v))


def dyadic(a):
    d = 1 << 46
    return [[Q(round((x+y)*d/2), d) for x,y in zip(u,v)]
            for u,v in zip(a, transpose(a))]


def suggestion(a, b, lam, bound, steps):
    a, b = [[[float(x) for x in row] for row in z] for z in (a,b)]
    n = len(a)
    z = [[0.]*n for _ in range(n)]
    prev = z
    def gradient(x):
        p = spectral(x, lambda u: lam/(lam+u))
        q = spectral(x, lambda u: lam/(lam-u))
        return plus(prod(p, prod(a,p)), prod(q, prod(b,q)), -1)

    for k in range(steps):
        w = plus(z, plus(z, prev, -1), k/(k+3))
        # The extrapolated point has norm at most three times the
        # constraint radius, still smaller than either lambda.
        x = plus(w, gradient(w), .3)
        prev, z = z, spectral(x, lambda u: min(bound, max(-bound, u)))
        if max(abs(y) for row in plus(prev, z, -1) for y in row) < 2.e-14:
            break
    return dyadic(scale(z, 1-1.e-11))


def majorant(x):
    # T >= +/- x implies tr|x| <= tr T by projection onto the two signs.
    g = dyadic(spectral(x, abs))
    for eps in (Q(1, 10**11), Q(1, 10**7), Q(1)):
        t = plus(g, eye(len(x)), eps)
        if all(definite(plus(t, x, s)) for s in (1, -1)):
            return diag(t)
    return sum(abs(v) for row in x for v in row)


def at_multiplier(a, b, l, radius, z):
    """On trace-one inputs use the minimizers at z for both endpoint checks."""
    unit = eye(len(a))
    lo, hi = l
    r, R = radius
    require(hi >= lo > R >= r > 0, "positive price intervals")
    require(all(definite(plus(scale(unit, r), z, s)) for s in (-1, 1)),
            "outside certified box")
    u = scale(inverse(plus(scale(unit, lo), z)), lo)
    v = scale(inverse(plus(scale(unit, lo), z, -1)), lo)
    dual = scale(plus(plus(a, b), plus(prod(a, u), prod(b, v)), -1), lo)
    dual = scale(plus(dual, transpose(dual)), Q(1, 2))
    if diag(dual) < 0:
        dual = scale(unit, 0)
    diff = plus(prod(u, prod(a, u)), prod(v, prod(b, v)), -1)
    x, y = plus(u, unit, -1), plus(v, unit, -1)
    cost = diag(prod(x, prod(a, x)))+diag(prod(y, prod(b, y)))
    upper = min(hi*cost+R*majorant(diff), 2*R)
    require(diag(dual) <= upper, "inconsistent saddle certificate")
    return dual, upper-diag(dual)


def price(n, l, radius, steps=220):
    """Return a lower matrix and a bound on the total trace shortfall.

    The lower bound is valid on every common invariant summand. The
    nonnegative shortfalls sum to the shortfall of the whole space.
    """
    adj = transpose(n)
    a, b = prod(n, adj), prod(adj, n)
    if a == b:
        return "normal", scale(a, 0), Q(0)
    norm = diag(a)
    require(norm == diag(b) and norm > 0, "equal traces")
    if all(x == 0 for row in prod(a, b) for x in row):
        lo, hi = [x*y/(x+y) for x, y in zip(l, radius, strict=True)]
        return "orthogonal ranges", scale(a, 2*lo), norm*(hi-lo)
    a, b = scale(a, 1/norm), scale(b, 1/norm)
    z = suggestion(a, b, float(l[0]), float(radius[0]), steps)
    if not all(definite(plus(scale(eye(len(a)), radius[0]), z, s)) for s in (1, -1)):
        z = scale(eye(len(a)), 0)
    lower, gap = at_multiplier(a, b, l, radius, z)
    # Realification doubles all traces. The matrix goes into a pairing
    # with an implicit factor 1/2, whereas the scalar gap is divided here.
    return "certified saddle bounds", scale(lower, norm), norm*gap/2
