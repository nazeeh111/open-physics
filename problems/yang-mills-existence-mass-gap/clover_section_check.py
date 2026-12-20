#!/usr/bin/env python3
"""Exact controls for Clover correlations on a calibrated Wilson family.

Run with Python 3, optionally using -ISB. Only the standard library is used.
These are finite identity checks. None verifies the continuum estimates,
the external upstream proof or a positive mass threshold.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import prod
from random import Random


def times(a, b):
    w, x, y, z = a
    u, v, r, s = b
    return (w*u-x*v-y*r-z*s, w*v+x*u+y*s-z*r,
            w*r+y*u+z*v-x*s, w*s+z*u+x*r-y*v)


def conj(a):
    w, x, y, z = a
    return w, -x, -y, -z


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def scale(c, a):
    return tuple(c*x for x in a)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


O = (0, 0, 0, 0)
E = tuple(tuple(int(i == j) for i in range(4)) for j in range(4))
I = E[0]
SPOKE = (O, E[0])
UNITS = [scale(sign, a) for sign in (-1, 1) for a in E]
UNITS += [scale(F(1, 2), a) for a in product((-1, 1), repeat=4)]


def square(a, b, s, t):
    x, y = scale(s, E[a]), scale(t, E[b])
    return ((O, x), (x, add(x, y)), (add(x, y), y), (y, O))


def canonical(xy):
    return tuple(sorted(xy))


PLANES = tuple(product((0, 1), (2, 3)))
CLOVER = {(a, b, s, t): square(a, b, s, t)
          for a, b in PLANES for s, t in product((-1, 1), repeat=2)}
THROUGH = {square(0, a, 1, t) for a in (1, 2, 3) for t in (-1, 1)}
FACES = set(CLOVER.values()) | THROUGH
LINKS = {canonical(e) for f in FACES for e in f}


def measure(link):
    values = {}
    for f in FACES:
        p = I
        for e in f:
            z = link[canonical(e)]
            p = times(p, z if e == canonical(e) else conj(z))
        values[f] = p
    R = values[square(0, 2, 1, 1)][0]
    D = sum(values[f][0] for f in THROUGH)
    S = {pair: O for pair in PLANES}
    for (a, b, s, t), f in CLOVER.items():
        z = values[f]
        part = scale(F(s*t, 4), (0,) + z[1:])
        S[a, b] = add(S[a, b], part)
    Y = dot(S[0, 2], S[1, 2]) + dot(S[0, 3], S[1, 3])
    return (R, D, Y)


def affine(link):
    table = {u: measure({**link, SPOKE: u}) for u in UNITS[:8]}
    rows = []
    for j in range(3):
        intercepts = {F(table[u][j]+table[scale(-1, u)][j], 2) for u in E}
        assert len(intercepts) == 1
        c = intercepts.pop()
        rows.append((c, tuple(table[u][j]-c for u in E)))
    return rows


def plane(a, b):
    aa, ab, bb = dot(a, a), dot(a, b), dot(b, b)
    disc = aa*bb-ab*ab
    assert disc > 0

    def project(v):
        va, vb = dot(v, a), dot(v, b)
        return add(scale(F(bb*va-ab*vb, disc), a),
                   scale(F(aa*vb-ab*va, disc), b))

    return project


def determinant(matrix):
    (a, b, c), (d, e, f), (g, h, i) = matrix
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def geometry():
    assert len(CLOVER) == 16 and len(THROUGH) == 6 and len(FACES) == 18
    assert len({canonical(e) for f in CLOVER.values() for e in f}) == 40
    assert len(LINKS) == 44
    assert {f for f in FACES if SPOKE in f} == THROUGH
    a = (F(3, 5), F(4, 5), 0, 0)
    b = (F(3, 5), 0, F(4, 5), 0)
    assert dot(a, a) == dot(b, b) == 1 and times(a, b) != times(b, a)
    base = dict.fromkeys(LINKS, I)
    for i, j, value in ((0, 2, a), (0, 1, b), (1, 2, b)):
        base[square(i, j, 1, 1)[1]] = value
    rows = affine(base)
    assert all(c == 0 for c, _ in rows)
    assert rows[0][1] == (F(3, 5), -F(4, 5), 0, 0)
    assert rows[1][1] == (F(26, 5), -F(4, 5), -F(4, 5), 0)
    assert rows[2][1] == (0, 0, -F(1, 50), F(1, 25))
    det = determinant([v[1:] for _, v in rows])
    assert det == F(16, 625)
    print(f"18 faces and 44 links. SU(2) tangent determinant {det}.")
    return base


def check_link(base):
    rng = Random(220279)
    links = [base] + [{e: rng.choice(UNITS) for e in sorted(LINKS)}
                      for _ in range(6)]
    affine_count = fiber_count = gauge_count = parity_count = 0
    for field in links:
        rows = affine(field)
        r, d, b = (v for _, v in rows)
        project = plane(d, b)
        normal = add(r, scale(-1, project(r)))
        assert dot(d, normal) == dot(b, normal) == 0
        norm = dot(normal, normal)
        assert norm > 0
        gauges = {x: rng.choice(UNITS) for x in sorted({p for e in LINKS for p in e})}
        for u in UNITS:
            link = {**field, SPOKE: u}
            R, D, Y = measure(link)
            assert -2 <= Y <= 2
            assert tuple(c+dot(v, u) for c, v in rows) == (R, D, Y)
            affine_count += 1
            gauge = {(x, y): times(times(gauges[x], v), conj(gauges[y]))
                     for (x, y), v in link.items()}
            assert measure(gauge) == (R, D, Y)
            gauge_count += 1
            if dot(normal, u):
                w = add(u, scale(F(-2*dot(normal, u), norm), normal))
                assert dot(w, w) == 1 and project(w) == project(u)
                R2, D2, Y2 = measure({**link, SPOKE: w})
                assert D2 == D and Y2 == Y
                assert R != R2 and R+R2 == 2*(rows[0][0]+dot(r, project(u)))
                assert dot(normal, w) == -dot(normal, u)
                assert dot(normal, w)**2 <= norm*(1-dot(project(w), project(w)))
                fiber_count += 1
        for axis in (0, 1):
            def flip(x):
                return x[:axis]+(-x[axis],)+x[axis+1:]

            # Time reflection reverses the distinguished spoke and gives
            # the other pair of axis-one faces. Supply those outer edges.
            extended = dict(field)
            flipped = {}
            for x, y in sorted(LINKS):
                f = flip(x), flip(y)
                extra = rng.choice(UNITS)
                v = extended.setdefault(canonical(f), extra)
                flipped[x, y] = v if f == canonical(f) else conj(v)
            assert measure(flipped)[2] == -measure(field)[2]
            parity_count += 1
    assert fiber_count >= 100
    print(f"{affine_count} affine tests, {fiber_count} residual reflections, "
          f"{gauge_count} gauge tests, {parity_count} odd parities.")


def thresholds():
    # Uniform rank grid, exact at every threshold used below.
    N = 120
    ranks = [F(2*k+1, 2*N) for k in range(N)]
    rows = []
    for j in range(N+1):
        y = F(4*j, N)-2
        positive = sum(u <= F(1, 2)+y/4 for u in ranks)
        assert positive == j and F(2*positive-N, N) == y/2
        rows.append((y, positive))
    cases = 0
    for (y, a), (z, b) in product(rows, repeat=2):
        mismatch = F(a*(N-b)+b*(N-a), N*N)
        assert 1-2*mismatch == y*z/4
        cases += 1
    # Conditioning on D is essential. A one-sided tilt of the rank grid
    # can change the mean. With D held constant it cancels exactly.
    mid = F(1, 2)
    assert sum(u for u in ranks if u <= mid) != sum(ranks)/2
    for weight in (1, 5, 13):
        assert sum(weight for u in ranks if u <= mid) == weight*N//2
    print(f"{cases} conditional products and a tilt countercheck.")


def calibration():
    curves = tuple(combinations(range(4), 2))
    columns = ((),) + tuple(combinations_with_replacement(curves, 2))
    assert len(columns) == 22

    def motion(column, signs, swap):
        p = (0, 1, 3, 2) if swap else (0, 1, 2, 3)
        c = prod(signs[i]*signs[j]*(1 if p[i] < p[j] else -1)
                 for i, j in column)
        return c, tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in column))

    L = {((0, 2), (1, 2)), ((0, 3), (1, 3))}
    rng = Random(6761)
    M = {(i, j): F(rng.randrange(-27, 27), 769)
         for i, j in product(columns, repeat=2)}
    v = {i: sum(M[i, j] for j in L) for i in columns}
    assert v[()] != 0
    accumulated = dict.fromkeys(columns, 0)
    for spatial, swap in product(product((-1, 1), repeat=3), (False, True)):
        signs = (1,) + spatial
        for column in columns:
            c, target = motion(column, signs, swap)
            accumulated[target] += F(signs[1]*c, 16)*v[column]
    delta = sum(v[j] for j in L)/2
    assert delta != 0
    assert all(accumulated[j] == (delta if j in L else 0) for j in columns)
    sigma = 1+delta
    count = 0
    for k, tau, theta in product(range(1, 12), (F(7, 3), -F(5, 4)),
                                 (F(1, 3), F(1, 5))):
        h = F(1, 3**k)
        alpha, raw, target = F(-3, 2), F(2, 7), F(-1, 17)
        X = alpha/tau*h**-4*theta**-2*target
        A = alpha/(sigma*tau)*h**-4*theta**-2
        residual = h**-4*theta**-2*(raw-sigma*target)
        assert A*raw-X == alpha/(sigma*tau)*residual
        assert A*tau*tau*raw-X != alpha/(sigma*tau)*residual
        count += 1
    print(f"22 components with one projected line and {count} calibrations.")


def filters():
    # Four transfer labels, with both energy signs, repeated ratios
    # and spatial momenta mod 3. Work on amplitudes before collecting.
    rng = Random(4183)
    vals = (1, 3, 3, 9)
    pairs = tuple(product(range(4), repeat=2))
    z = {p: F(vals[p[0]], vals[p[1]]) for p in pairs}
    labels = {p: (z[p], (p[0]-p[1]) % 3) for p in pairs}
    assert min(z.values()) < 1 < max(z.values())
    assert len(set(labels.values())) < len(labels)
    weights = {p: max(z[p]**4, z[p]**-4) for p in pairs}

    def sqnorm(x, w):
        return sum(w[p]*x[p]**2 for p in pairs)

    trials = 48
    for _ in range(trials):
        signal = {p: F(rng.randrange(-15, 16), 17) for p in pairs}
        actual = {p: signal[p]+F(rng.randrange(-5, 6), 1061) for p in pairs}
        err = {p: actual[p]-signal[p] for p in pairs}
        ids = sorted(set(labels.values()))
        gain = {label: F(rng.randrange(-29, 30), 29) for label in ids}
        test = {p: gain[labels[p]]**2*weights[p] for p in pairs}
        tv = sum(abs(sum((actual[p]**2-signal[p]**2)*weights[p]
                         for p in pairs if labels[p] == v)) for v in ids)
        bound = sqnorm(err, weights)
        assert bound <= sum((z[p]**4+z[p]**-4)*err[p]**2 for p in pairs)
        assert tv**2 <= bound*sqnorm({p: actual[p]+signal[p] for p in pairs},
                                     weights)
        a, b = sqnorm(actual, test), sqnorm(signal, test)
        assert abs(a-b) <= tv
        assert max(0, a+b-bound)**2 <= 4*a*b
    print(f"{trials} weighted signed-transfer tests with repeated joint labels.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to keep assertions active.")
    check_link(geometry())
    thresholds()
    calibration()
    filters()
