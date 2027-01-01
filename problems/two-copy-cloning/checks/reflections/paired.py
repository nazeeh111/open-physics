"""Certified optimization over the entire controlled reflection family.

Question weights in this file are paired. Both upper and lower tests are
exact. A second trial avoids indefinite subdivision at the algebraic answer.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, gcd, lcm
from pathlib import Path
from runpy import run_path

support = run_path(str(Path(__file__).with_name("transition.py")))
P = support["P"]
split = support["split"]
check = support["check"]


def polynomial_data():
    """Build the two even polynomials at the independent variables R,h,y.

    Scaling out T^2 makes the desired cap F an extra scalar of degree at
    most two. Interpolate that variable once at 0,1,-1.
    """
    r, h, y = (P({tuple(int(j == k) for j in range(3)): 1}) for k in range(3))
    D = 2+r*r
    N = D+h*h
    B = D*(2+r+h)
    C = D+h*(2-r)
    E = 1+r
    L = y*N+4*D
    J = y*N*N+16*D*h*h

    def values(f):
        z = D*f-E**2
        w = 4*D*N*N*f-(B+h*C)**2
        a = 4*L*z-y*C*C
        b = J*w-y*N*N*(B-h*C)**2
        d = a*b-8*z*y*h*h*E**2*N*N*J
        return a, d

    for p0, p1, m1 in zip(values(0), values(1), values(-1)):
        # Twice the coefficient polynomial, increasing in F.
        yield [p0+p0, p1-m1, p1+m1-2*p0]


def transpose(x):
    return list(map(list, zip(*x)))


@lru_cache(None)
def weights(n, k):
    """Homogenize R=2r-(1-r), h=z/(1-z), using a positive denominator."""
    return [[sum(comb(a, j)*(-1)**(a-j)*2**j*comb(n-a, i-j)
                 for j in range(max(0, i+a-n), min(a, i)+1))
             * factorial(i)*factorial(n-i) for a in range(n+1)]
            for i in range(n+1)], [factorial(j)*factorial(k-j) for j in range(k+1)]


@lru_cache(None)
def data():
    output = []
    for poly, k in zip(polynomial_data(), (2, 10)):
        n = max(i for p in poly for i, _, _ in p.v)
        m = max(l for p in poly for _, _, l in p.v)
        W, V = weights(n, k)
        tables = []
        for t, p in enumerate(poly):
            for l in range(m+1):
                raw = [[p.v.get((a, j, l), 0) for a in range(n+1)] for j in range(k+1)]
                if not any(any(row) for row in raw):
                    continue
                grid = tuple(tuple(V[j]*sum(c*x for c, x in zip(W[i], row))
                                   for j, row in enumerate(raw)) for i in range(n+1))
                tables.append((t, l, grid))
        check(all(j <= k for p in poly for _, j, _ in p.v), "compactification degree")
        output.append((m, tables))
    return output


def bernstein(y, f):
    out = []
    for m, tables in data():
        acc = []
        for a, b, matrix in tables:
            factor = (y.numerator**b * y.denominator**(m-b) *
                      f.numerator**a * f.denominator**(2-a))
            if not acc:
                acc = [[0]*len(row) for row in matrix]
            for total, row in zip(acc, matrix):
                for j, v in enumerate(row):
                    total[j] += factor*v
        out.append(acc)
    return out


def children(a):
    # First split the row coordinate, then the column coordinate.
    for side in zip(*(split(row) for row in transpose(a))):
        for child in zip(*(split(row) for row in transpose(side))):
            yield child


def normal(r, z):
    # Multiply (2, -R-h, -R+h) by 1-z before clearing denominators.
    a = (3*r-1)*(1-z)
    v = (2*(1-z), -a-z, z-a)
    d = lcm(*(x.denominator for x in v))
    u = [int(x*d) for x in v]
    g = gcd(*u)
    return tuple(x//g for x in u)


def criterion(y, f, r, z):
    """Evaluate the two cleared tests at a proposed lower-bound witness."""
    R = 3*r-1
    t = 1-z
    D = 2+R*R
    E = 1+R
    N = D*t*t+z*z
    L = y*N+4*D*t*t
    J = y*N*N+16*D*z*z*t*t
    C = D*t+z*(2-R)
    B = D*((2+R)*t+z)
    Z = D*f-E*E
    a = 4*L*Z-y*C*C
    b = J*(4*D*N*N*f-(B*t+z*C)**2)-y*N*N*(B*t-z*C)**2
    return a, a*b-8*Z*y*z*z*E*E*N*N*J


def trial(p, w):
    """Yield on unfinished levels. Return a gate or a positive cover."""
    q = Q(1, 2)-p
    s, e = 4*w/q-4, 4*w/p-4
    y = s-2
    f = y*(e-1)/8
    if y <= 0 or e <= 1 or f < 2*s/(s+1):
        yield ("lower", (1, -1, 0), 0)
        return
    if f < (7*s+10)/(4*(s+2)):
        yield ("lower", (1, -1, -1), 0)
        return
    a, b = bernstein(y, f)
    queue = [(a, b, 0, 0)]
    depth = nodes = 0
    while queue:
        remaining = []
        for a, b, i, j in queue:
            nodes += 1
            if all(min(row) > 0 for row in a) and all(min(row) >= 0 for row in b):
                continue
            for u, v in ((0, 0), (0, 1), (1, 0), (1, 1)):
                if min(a[-u][-v], b[-u][-v]) < 0:
                    r, z = Q(i+u, 2**depth), Q(j+v, 2**depth)
                    check(min(criterion(y, f, r, z)) < 0, "direct contact check")
                    yield ("lower", normal(r, z), nodes)
                    return
            for k, (x, t) in enumerate(zip(children(a), children(b))):
                remaining.append((x, t, 2*i+k//2, 2*j+k%2))
        queue = remaining
        depth += 1
        if queue:
            yield None
    yield ("upper", None, nodes)


def compare(p, left, right):
    # Use bisection when quick. Otherwise continue the first test alongside
    # a distinct interior point. At most one can equal the exact maximum.
    mid = (left+right)/2
    runs = [(mid, trial(p, mid))]
    level = 0
    while True:
        for x, solver in runs:
            result = next(solver)
            if result is not None:
                return x, result
        level += 1
        if level == 18:
            t = (left+2*right)/3
            runs.append((t, trial(p, t)))


def optimize(p, digits):
    check(0 < p < Q(1, 2), "use strictly positive paired weights")
    check(1 <= digits <= 32, "precision must be 1 to 32")
    scale = 10**(digits+1)
    lo, hi, gate = Q(0), Q(1), (1, -1, 0)
    cells = 0
    while (hi-lo)*scale > 4:
        w, (tag, norm, count) = compare(p, lo, hi)
        if tag == "lower":
            lo, gate = w, norm
        else:
            hi, cells = w, count
    return (lo*scale)//1, (hi*scale)//1+1, gate, cells


def verify_upper(p, high, limit=112):
    """Rebuild the upper bound at a rounded, strictly larger test value."""
    g = trial(p, high)
    for _ in range(limit):
        result = next(g)
        if result:
            tag, _, count = result
            check(tag == "upper", "upper endpoint too small")
            return count
    raise ArithmeticError("could not certify the upper endpoint at the requested depth")


def verify_lower(p, low, gate):
    """Independent witness in the fully even two-dimensional sector."""
    q = Q(1, 2)-p
    s, e = 4*low/q-4, 4*low/p-4
    check(len(gate) == 3 and any(gate) and all(type(i) is int for i in gate),
          "expected a nonzero integer direction")
    if s <= 2 or e <= 1:
        check(tuple(gate) == (1, -1, 0), "the elementary lower test uses the cycle")
        return
    a, b, c = gate
    if a:
        R, h = Q(-b-c, a), Q(c-b, a)
        check(-1 <= R <= 2 and h >= 0, "direction outside the selected chart")
        D = 2 + R*R
        N = D+h*h
        kappa = (D-h*h)/N
        C = D+h*(2-R)
        G = D*(2+R+h)
        chi = (1+R)**2/D
        A = C*C/(4*D*N)
        B = h*h*chi/(2*N)
        plus = (G+h*C)**2/(4*D*N*N)
        minus = (G-h*C)**2/(4*D*N*N)
        t = s-2
        f = (e-1)*t/8
        test = f-chi-t*A/(s+2*kappa)
        other = f-plus-t*minus/(s+2-4*kappa*kappa)-t*B/(s+2*kappa)
        check(min(test, other, test*other-A*B*(t/(s+2*kappa))**2) < 0,
              "lower direction does not exceed its trial value")
    else:
        # At this pure odd direction U=H. Read the corner
        # directly from its limiting even matrix with R=0.
        check(b == -c, "bad direction at infinity")
        test, det = criterion(s-2, (s-2)*(e-1)/8, Q(1, 3), Q(1))
        check(min(test, det) < 0, "singular corner failed")


def certificate(p, digits):
    lo, hi, n, _ = optimize(p, digits)
    # Rounding down can leave the region where the mixed inverse exists.
    # At that point the cycle beats the rounded trial without inversion.
    w = Q(lo, 10**(digits+1))
    if 4*w <= max(6*(Q(1, 2)-p), 5*p):
        n = (1, -1, 0)
    return {"format": "paired-1", "endpoint": str(p), "digits": digits,
            "interval": [lo, hi], "normal": list(n)}


def verify(report):
    check(type(report) is dict and set(report) ==
          {"format", "endpoint", "digits", "interval", "normal"} and
          report["format"] == "paired-1", "invalid paired certificate")
    k = report["digits"]
    check(type(k) is int and 1 <= k <= 32, "expected precision 1 to 32")
    raw = report["endpoint"]
    check(type(raw) is str and 0 < len(raw) <= 152 and set(raw) <= set("0123456789/"),
          "expected an exact fraction for the endpoint probability")
    p = Q(raw)
    check(0 < p < Q(1, 2), "invalid endpoint weight")
    check(type(report["interval"]) is list and type(report["normal"]) is list,
          "expected interval and direction arrays")
    lo, hi = report["interval"]
    base = 10**(k+1)
    check(type(lo) is type(hi) is int and 0 <= lo < hi <= base and hi-lo <= 5,
          "invalid bracket")
    verify_lower(p, Q(lo, base), report["normal"])
    return verify_upper(p, Q(hi, base))
