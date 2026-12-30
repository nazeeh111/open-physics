"""Choose an integer interior sample or a bounded set of integer slices.

Uses exact rational support LPs. The independent proof reader needs none
of this geometry. See geometry.tex for the bounds and arithmetic invariants.
"""

from fractions import Fraction as Q
from math import ceil, floor, gcd, isqrt, lcm, prod

from price_check import dot, minus, need, reduced_basis, unit
from small_lp import maximize


def combine(x, a, y, b):
    return tuple(a * u + b * v for u, v in zip(x, y, strict=True))


def level_bound(d):
    """Maximum number of integer levels for a nonempty split in dimension d."""
    need(d >= 1, "positive dimension required")
    # ceil(3(d+1) sqrt(d * sum((3/2)**j for j < d))).
    num = 9 * d * (d + 1) ** 2 * (3**d - 2**d)
    return 1 + isqrt((num - 1) // (1 << (d - 1)))


def _nearest(a, b):
    """Nearest integer, with ties toward zero. Denominator must be positive."""
    q, r = divmod(abs(a), b)
    q += 2 * r > b
    return -q if a < 0 else q


def _primitive(v):
    u = lcm(*(x.denominator for x in v))
    w = tuple(x.numerator * (u // x.denominator) for x in v)
    g = gcd(*w) or 1
    return tuple(x // g for x in w)


def _kernel(n, rows):
    """Integer columns spanning the rational kernel. No saturation assumed."""
    echelon = reduced_basis(_primitive(a) for a in rows)
    free = [i for i in range(n) if i not in echelon]
    width = len(free)
    scale = prod(abs(a[i]) for i, a in echelon.items())
    cols = [None] * n
    for k, i in enumerate(free):
        cols[i] = tuple(scale * int(k == j) for j in range(width))
    for i in sorted(echelon, reverse=True):
        a = echelon[i]
        terms = [(a[j], cols[j]) for j in range(i + 1, n) if a[j]]
        cols[i] = tuple(-sum(v * row[k] for v, row in terms) // a[i] for k in range(width))
    g = gcd(*(v for row in cols for v in row))
    if g > 1:
        cols = [tuple(x // g for x in row) for row in cols]
    return free, cols


def _bezout(a, b):
    """Positive gcd and its multipliers, given a > 0."""
    x, y = a, abs(b)
    s, t, u, v = 1, 0, 0, 1
    while y:
        q, xnew = divmod(x, y)
        x, y = y, xnew
        s, t, u, v = u, v, s - q * u, t - q * v
    return x, s, t if b >= 0 else -t


def _chart(r, eq):
    """Unimodular rows, split into forms fixed by eq and free coordinates."""
    indices, projection = _kernel(r, (a for a, _ in eq))
    d = len(indices)
    # Each row of projection is the restriction of that coordinate to
    # the direction space. Reduce these rows, tracking the ambient forms.
    triangular = [projection[i] for i in indices]
    forms = [unit(r, i) for i in indices]
    fixed = []
    for i, row in enumerate(projection):
        if i in indices:
            continue
        f = unit(r, i)
        for j in range(d):
            a, b = triangular[j][j], row[j]
            if not b:
                continue
            if b % a == 0:
                row = combine(row, 1, triangular[j], -(b // a))
                f = combine(f, 1, forms[j], -(b // a))
            else:
                g, s, t = _bezout(a, b)
                old, old_f = triangular[j], forms[j]
                triangular[j] = combine(old, s, row, t)
                forms[j] = combine(old_f, s, f, t)
                row = combine(old, -(b // g), row, a // g)
                f = combine(old_f, -(b // g), f, a // g)
        need(not any(row), "projection elimination failed")
        fixed.append(f)
        # Reduce the off-diagonal entries after every insertion. Only
        # these restricted coordinates determine the next pivot.
        for j in range(1, d):
            for h in range(j):
                q = triangular[h][j] // triangular[j][j]
                if q:
                    triangular[h] = combine(triangular[h], 1, triangular[j], -q)
                    forms[h] = combine(forms[h], 1, forms[j], -q)
    return fixed, forms


def _image(forms, x):
    return tuple(dot(a, x) for a in forms)


def _normal(forms, edges):
    """A primitive form independent of the equations and constant on prior edges."""
    free, kernel = _kernel(len(forms), edges)
    need(bool(free), "no free direction")
    coeff = _primitive(tuple(row[-1] for row in kernel))
    return tuple(dot(coeff, u) for u in zip(*forms, strict=True))


def _extrema(rows, form):
    lo, _ = maximize(rows, minus(form))
    hi, _ = maximize(rows, form)
    need(lo is not None and hi is not None, "expected feasible relaxation")
    return (dot(form, lo), lo), (dot(form, hi), hi)


def _coordinates(forms, vertices):
    return tuple(_image(forms, x) for x in vertices)


def _gram(coords):
    """Scaled leading and mixed minors of the centered row Gram matrix."""
    n = len(coords)
    d = n - 1
    denominators = [lcm(*(x.denominator for x in v)) for v in coords]
    common = lcm(*denominators)
    # Every d-column minor clears with this product, also when a point
    # has a large denominator shared by many of its coordinates.
    product = prod(denominators) // gcd(*denominators)
    correction = (product // common) ** 2
    rows = [
        tuple(x.numerator * (common // x.denominator) for x in row)
        for row in zip(*coords, strict=True)
    ]
    totals = list(map(sum, rows))
    L = [
        [(n * dot(rows[i], rows[j]) - totals[i] * totals[j]) * correction for j in range(i + 1)]
        for i in range(d)
    ]
    D = [n * product * product]
    for k in range(d):
        pivot = L[k][k]
        need(pivot > 0, "simplex must be nonsingular")
        for i in range(k + 1, d):
            for j in range(k + 1, i + 1):
                L[i][j] = (pivot * L[i][j] - L[i][k] * L[j][k]) // D[k]
        D.append(pivot)
    return D, [row[:-1] for row in L]


def _reduce(forms, vertices):
    """Exact LLL with delta = 11/12. Track integer linear forms throughout."""
    forms = list(forms)
    D, L = _gram(_coordinates(forms, vertices))
    d = len(forms)
    k = 1
    while k < d:
        for j in range(k - 1, -1, -1):
            q = _nearest(L[k][j], D[j + 1])
            if q:
                forms[k] = combine(forms[k], 1, forms[j], -q)
                for h in range(j):
                    L[k][h] -= q * L[j][h]
                L[k][j] -= q * D[j + 1]
        a, b, c = D[k - 1 : k + 2]
        z = L[k][k - 1]
        numerator = a * c + z * z
        if 12 * numerator >= 11 * b * b:
            k += 1
            continue
        forms[k - 1], forms[k] = forms[k], forms[k - 1]
        L[k - 1][:], L[k][: k - 1] = L[k][: k - 1], L[k - 1][:]
        D[k] = numerator // b
        for i in range(k + 1, d):
            x, y = L[i][k - 1 : k + 1]
            L[i][k - 1] = (a * y + z * x) // b
            L[i][k] = (c * x - z * y) // b
        k = max(1, k - 1)
    return forms, D, L


def _rounded_image(coords, D, L):
    """Enforce successive integral form values in orthogonal directions."""
    result = []
    residuals = []
    for i, values in enumerate(zip(*coords, strict=True)):
        mean = Q(sum(values), len(values))
        h = -mean.numerator * (D[0] // mean.denominator)
        # Eliminate earlier orthogonal directions. The scaled residual h
        # is a mixed minor, so each quotient here is integral.
        for j in range(i):
            h = (D[j + 1] * h - L[i][j] * residuals[j]) // D[j]
        y = _nearest(-h, D[i])
        result.append(y)
        residuals.append(h + y * D[i])
    return tuple(result)


def _barycentric(coords, target):
    """Coordinates of target in an affine simplex by fraction-free elimination."""
    n = len(coords)
    cols = []
    for v in (*coords, target):
        q = lcm(*(x.denominator for x in v))
        cols.append((q, *(x.numerator * (q // x.denominator) for x in v)))
    M = [list(row) for row in zip(*cols, strict=True)]
    previous = 1
    for k in range(n - 1):
        if not M[k][k]:
            h = next(i for i in range(k + 1, n) if M[i][k])
            M[k], M[h] = M[h], M[k]
        pivot = M[k][k]
        for i in range(k + 1, n):
            z = M[i][k]
            for j in range(k + 1, n + 1):
                M[i][j] = (pivot * M[i][j] - z * M[k][j]) // previous
        previous = pivot
    det = M[-1][-2]
    need(det != 0, "singular simplex")
    numer = [0] * n
    for i in range(n - 1, -1, -1):
        rest = sum(M[i][j] * numer[j] for j in range(i + 1, n))
        numer[i] = (det * M[i][-1] - rest) // M[i][i]
    return tuple(Q(u * cols[j][0], det * cols[-1][0]) for j, u in enumerate(numer))


def deep_or_levels(r, rows, eq, point):
    """Choose an integral deep point or an exact interval of integer levels.

    The polytope is x >= 0 with a*x <= b for each (a,b) in rows. It must
    be bounded, point must belong to it, and every (a,b) in eq must hold
    with equality throughout it. All numbers are integers or Fractions.

    Return (x,None,None) or (a,ceil(min a*x),floor(max a*x)). A reversed
    interval is empty. Every form with a nonempty range augments the rank
    of eq. No dimension-specific fallback or search limit is required.
    """
    point = tuple(Q(x) for x in point)
    rows = tuple(rows)
    eq = tuple(eq)
    need(len(point) == r and all(x >= 0 for x in point), "expected nonnegative point")
    need(all(dot(a, point) <= b for a, b in rows), "point outside relaxation")
    need(all(dot(a, point) == b for a, b in eq), "point outside equality slice")
    fixed, forms = _chart(r, eq)
    for a in fixed:
        t = dot(a, point)
        if t.denominator != 1:
            return a, ceil(t), floor(t)
    d = len(forms)
    if not d:
        return tuple(map(int, point)), None, None

    # The resulting edge coordinates have a triangular enclosure of
    # determinant one, independent of the initial point.
    base = _image(forms, point)
    vertices = [point]
    edges = []
    for _ in range(d):
        a = _normal(forms, edges)
        lo, hi = _extrema(rows, a)
        left, right = ceil(lo[0]), floor(hi[0])
        if right <= left:
            return a, left, right
        v = dot(a, point)
        x = hi[1] if hi[0] - v >= v - lo[0] else lo[1]
        vertices.append(x)
        edges.append(combine(_image(forms, x), 1, base, -1))

    limit = level_bound(d)
    threshold = d * (d + 1) * (3**d - 2**d)
    while True:
        forms, D, L = _reduce(forms, vertices)
        coords = _coordinates(forms, vertices)
        # Require the norm threshold even if rounding might succeed sooner.
        # It guarantees a lower bound on the volume in every sampling round.
        if (D[1] << (d - 1)) >= threshold * D[0]:
            image = _rounded_image(coords, D, L)
            weights = _barycentric(coords, image)
            need(min(weights) >= Q(1, 2 * (d + 1)), "insufficient barycentric depth")
            x = tuple(dot(weights, z) for z in zip(*vertices, strict=True))
            need(all(v.denominator == 1 for v in x), "nonintegral lift")
            return tuple(map(int, x)), None, None

        a = forms[0]
        lo, hi = _extrema(rows, a)
        left, right = ceil(lo[0]), floor(hi[0])
        if right - left + 1 <= limit:
            return a, left, right

        # An excessively long range supplies a vertex that increases the
        # simplex volume by a factor greater than 3/2.
        mean = Q(sum(v[0] for v in coords), d + 1)
        x = hi[1] if hi[0] - mean >= mean - lo[0] else lo[1]
        coeff = _barycentric(coords, _image(forms, x))
        j = max(range(d + 1), key=lambda i: abs(coeff[i]))
        need(2 * abs(coeff[j]) > 3, "volume growth bound failed")
        vertices[j] = x
