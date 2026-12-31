#!/usr/bin/env python3
"""Independent finite checks for investigations/information.md. Standard library only."""
from fractions import Fraction as F
from itertools import combinations, product
from math import acosh, asinh, comb, cos, exp, factorial, isclose, pi, sin, sqrt
from random import Random


def plus(x, i, n=None):
    return tuple(a if i != j else a + 1 if n is None else (a + 1) % n
                 for j, a in enumerate(x))


def quat(u, v):
    a, b, c, d = u
    e, f, g, h = v
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def conj(q):
    a, b, c, d = q
    return a, -b, -c, -d


def exp_su2(v):
    r = sqrt(sum(x*x for x in v))
    c = sin(r) / r if r else 1
    return cos(r), *(x*c for x in v)


def face(x, i, j, n=None):
    return ((x, i), (plus(x, i, n), j), (plus(x, j, n), i), (x, j))


def slice_action(step, sign):
    """Exact Wilson spatial action formula at a displaced SU(2) configuration."""
    n = 4
    sites = list(product(range(n), repeat=3))
    sq = face((0, 0, 0), 0, 1, n)
    z = dict(zip(sq, (1, 1, -1, -1)))
    U = {}
    for x, i in product(sites, range(3)):
        hc = sign * step**2 / sqrt(n**3)
        U[x, i] = exp_su2((hc if i == 0 else 0, hc if i == 1 else 0,
                             step**3*z.get((x, i), 0)))
    total = 0
    for x, (i, j) in product(sites, combinations(range(3), 2)):
        a, b, c, d = [U[e] for e in face(x, i, j, n)]
        q = quat(quat(a, b), conj(quat(d, c)))
        assert abs(sum(y*y for y in q) - 1) < 1e-12
        total += ((q[0]-1)**2 + sum(y*y for y in q[1:]))/2
    return total


def test_spectrum():
    n = 4
    values = []
    for step in (0.25, 0.125, 0.0625):
        sym = (slice_action(step, 1) + slice_action(step, -1)
               - 2*slice_action(step, 0))/(2*step**8)
        values.append(sym)
    expected = 2/n**3
    assert abs(values[-1]-expected) < 0.005
    assert abs(values[-1]-expected) < abs(values[0]-expected)/8
    # Adjoint SU(2) twists carry phases 0, +/- twice the class angle.
    def energy(angles):
        return sum(2*asinh(sqrt(sum(sin((2*pi*x+charge*a)/(2*n))**2
                                     for x, a in zip(k, angles))))
                   for k in product(range(n), repeat=3)
                   for charge in (0, -2, 2))
    base = energy((0, 0, 0))
    assert abs(energy((pi, pi, pi)) - base) < 1e-10
    for ang in [(pi/4, 0, 0), (pi/2, pi/2, 0), (pi/3, pi/5, pi/6)]:
        assert energy(ang) > base
    # One Gaussian mode, direct Rayleigh kernel integration.
    for a in (F(1, 11), F(2), F(10)):
        s = float(a)
        q = 1 + s/2
        alpha = sqrt(q*q-1)
        for x in (-1.25, 0.0, 2.5):
            y = exp(-q*x*x/2 + x*x/(2*(q+alpha))) / sqrt(q+alpha)
            assert isclose(y, exp(-acosh(q)/2-alpha*x*x/2), rel_tol=1e-12)
    print("SU(2) 4^3 spatial Wilson potential, symmetric quartic coefficient",
          [round(y, 8) for y in values], "target", expected)
    print("SU(2) central seam spectrum, 3 noncentral twists, Gaussian modes passed")


def exp_upper(x):
    assert F(0) <= x <= F(1)
    return (sum(x**j / factorial(j) for j in range(13))
            + (x**13/factorial(13))/(1-x/14))


def test_strong():
    b = F(1, 25)
    q0 = F(83, 1000)
    d = 1 + (exp_upper(5*b)*(exp_upper(b)-1)-b)/4
    q_upper = 1 - 1/(exp_upper(2*b)*d*d)
    assert 0 < q_upper < q0
    def theta(q):
        return 4*(1+12*q/(1-9*q))*25*q**4*(4-10*q)*(1-q)/(1-5*q)**4
    assert theta(q0) < F(59, 100)
    # Exact isotropic and anisotropic tests use the same upper envelope.
    # For temporal-only Wilson action one fundamental spatial square on
    # SU(2) is an eigenvector with normalized eigenvalue (I_2/I_1)^4.
    def bessel_bounds(n):
        terms = [(b/2)**(n+2*j)/(factorial(j)*factorial(j+n))
                 for j in range(13)]
        lower = sum(terms[:-1])
        upper = lower + terms[-1]/(1-b*b/(4*13*(13+n)))
        return lower, upper
    c = bessel_bounds(2)[1]/bessel_bounds(1)[0]
    assert 0 < c**4 < theta(q0) < 1
    for s, h in ((1, 2), (2, 1), (3, 3)):
        t = (c**4)**h
        r = theta(q0)**h
        assert (c**4)**s*(1-t)*(r-t) > 0
    print("Strong coupling at beta=1/25, q <=", float(q_upper),
          "theta(0.083) =", float(theta(q0)),
          "temporal-only SU(2) square eigenvalue <=", float(c**4))


def test_peeling():
    # Two squares sharing one link, in the xy and xz planes, at two times.
    # U in Z/2, a finite test of the exact positive expansion and of deleting
    # temporal leaves. The two times have open temporal boundary.
    squares = ((0, 1, 2, 3), (0, 4, 5, 6))
    edges = ((0, 1), (1, 2), (2, 3), (3, 0), (1, 4), (4, 5), (5, 0))
    # Temporal gauge fixes the six connecting links. At time 0 all spatial
    # links except 3 and 6 are a spanning tree. Nine links remain.
    faces = [set(sq) for sq in squares]
    faces += [{7+i for i in sq} for sq in squares]
    faces += [{i, 7+i} for i in range(7)]
    m = len(faces)
    count = 1 << m
    accum = [[0]*count for _ in range(4)]
    low, high = 40**2, 41**2
    weight = [1]*count
    for values in product((1, -1), repeat=9):
        U = [1, 1, 1, values[0], 1, 1, values[1], *values[2:]]
        spins = []
        for square in faces:
            x = 1
            for i in square:
                x *= U[i]
            spins.append(x)
        f, g = spins[0], spins[3]
        w = [high if x == 1 else low for x in spins]
        for mask in range(count):
            if mask:
                b = mask & -mask
                weight[mask] = weight[mask ^ b]*w[b.bit_length()-1]
            a = weight[mask]
            accum[0][mask] += a
            accum[1][mask] += a*f
            accum[2][mask] += a*g
            accum[3][mask] += a*f*g
    zz, ff, gg, fg = accum
    # Two-copy contribution with any subset of mask permitted active.
    masses = [low**(2*(m-a.bit_count()))*zz[a]**2 for a in range(count)]
    delta = [low**(2*(m-a.bit_count()))*(zz[a]*fg[a]-ff[a]*gg[a])
             for a in range(count)]
    direct = delta[-1]
    total = masses[-1]
    for i in range(m):
        for mask in range(count):
            if mask & (1 << i):
                delta[mask] -= delta[mask ^ (1 << i)]
                masses[mask] -= masses[mask ^ (1 << i)]
    assert sum(delta) == direct and sum(masses) == total
    assert direct != 0 and min(masses) >= 0
    surviving = 0
    for mask in range(count):
        active = {i for i in range(7) if mask & (1 << (i+4))}
        while True:
            degree = [sum(v in edges[i] for i in active) for v in range(6)]
            nxt = {i for i in active if all(degree[v] >= 2 for v in edges[i])}
            if nxt == active:
                break
            active = nxt
        groups = [faces[i] for i in range(4) if mask & (1 << i)]
        while active:
            component = {active.pop()}
            while True:
                vertices = {v for i in component for v in edges[i]}
                nxt = {i for i in active if vertices.intersection(edges[i])}
                if not nxt:
                    break
                component |= nxt
                active -= nxt
            assert len(component) >= 4
            groups.append(component | {i+7 for i in component})
        reached = set(faces[0])
        for _ in range(2*m):
            for group in groups:
                if group & reached:
                    reached |= group
        if not reached & faces[3]:
            assert delta[mask] == 0
        if delta[mask]:
            surviving += 1
            assert (mask >> 4).bit_count() >= 4
    print("Finite Z/2 Wilson test with exp(beta)=41/40, all", count,
          "activation choices verified,", surviving, "nonzero signed contributions")


# Exact modular arithmetic on reductions of rational SU(2) quaternions.
# Nonzero minors certify lower ranks for these rational lifts.
MOD = 65537
ID = (1, 0, 0, 0)
BASIS = [(0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]


def mod(q):
    return tuple(a % MOD for a in q)


def random_unit(rng):
    x, y, z = [rng.randint(-99, 99) for _ in range(3)]
    t = x*x + y*y + z*z
    q = mod(tuple(u * pow(t+1, -1, MOD) for u in (1-t, 2*x, 2*y, 2*z)))
    assert mod(quat(q, conj(q))) == ID
    return q


def cross(x, y):
    a, b, c = x
    d, e, f = y
    return b*f-c*e, c*d-a*f, a*e-b*d


def rank(rows):
    piv = {}
    for raw in rows:
        row = {k: v % MOD for k, v in raw.items() if v % MOD}
        while row:
            c = min(row)
            if c not in piv:
                z = pow(row[c], -1, MOD)
                piv[c] = {k: v*z % MOD for k, v in row.items()}
                break
            f = row[c]
            for k, v in piv[c].items():
                w = (row.get(k, 0)-f*v) % MOD
                if w:
                    row[k] = w
                elif k in row:
                    del row[k]
    return len(piv)


def test_bianchi():
    rng = Random(123987)
    def simplex(n):
        return [x for x in product(range(n+1), repeat=4) if sum(x) <= n]
    sites = simplex(2)
    links = list(product(simplex(3), range(4)))
    assert (len(sites), len(links), len(simplex(4))) == (15, 140, 70)
    number = {e: i for i, e in enumerate(links)}
    U = {e: random_unit(rng) for e in links}
    W = {e: tuple(rng.randint(-30, 30) for _ in range(3)) for e in links}
    exact, linear = {}, {}
    for index, x in enumerate(sites):
        exact[x], linear[x] = [], []
        for i, j in combinations(range(4), 2):
            r, s = [{} for _ in range(3)], [{} for _ in range(3)]
            p = ID
            flux = [0, 0, 0]
            for edge, a in zip(face(x, i, j), (1, 1, -1, -1)):
                if a < 0:
                    p = mod(quat(p, conj(U[edge])))
                flux = [f+a*w for f, w in zip(flux, W[edge])]
                for k, base in enumerate(BASIS):
                    rotated = mod(quat(quat(p, base), conj(p)))
                    col = 3*number[edge]+k
                    s[k][col] = a
                    for rr in range(3):
                        r[rr][col] = a*rotated[rr+1]
                if a > 0:
                    p = mod(quat(p, U[edge]))
            for k, base in enumerate(BASIS):
                for rr, val in enumerate(cross(base[1:], flux)):
                    s[rr][3*len(links)+3*index+k] = 2*val
            exact[x] += r
            linear[x] += s
    for which, rows in [('nonlinear', exact), ('framed curl', linear)]:
        def subrank(selected):
            return rank(row for x in selected for row in rows[x])
        full = subrank(sites)
        assert full == 255, (which, full)
        results = []
        origin = (0, 0, 0, 0)
        for cut in ([origin], [plus(origin, 0)], [x for x in sites if sum(x) == 1],
                    [x for x in sites if x[0]], [x for x in sites if sum(x) <= 1]):
            value = subrank(cut)+subrank([x for x in sites if x not in cut])
            results.append(value)
        assert min(results[:4]) > full
        print("SU(2)", which, "rank", full, "sum ranks across four adjacent cuts",
              results[:4], "additional outer-shell test", results[4])


def test_pivots():
    for n in (4, 6, 9):
        sites = list(product(range(n), repeat=4))
        tree, hol, open_edges, wrapping = [], [], [], []
        for x, i in product(sites, range(4)):
            js = [j for j in range(4) if x[j] and j != i]
            if x[i] == n-1:
                (wrapping if js else hol).append((x, i))
            elif any(j > i for j in js):
                open_edges.append((x, i))
            else:
                tree.append((x, i))
        assert len(tree) == n**4-1 and len(hol) == 4
        known = set(tree+hol)
        faces = set()
        for edges in (open_edges, wrapping):
            for x, i in sorted(edges, key=lambda e: sum(e[0])):
                j = max(j for j in range(4) if j != i and x[j])
                y = tuple(a-(k == j) for k, a in enumerate(x))
                p = frozenset(face(y, i, j, n))
                assert p-known == {(x, i)} and p not in faces
                known.add((x, i))
                faces.add(p)
        assert len(faces) == 3*n**4-3 and len(known) == 4*n**4
    print("Wilson tree, seam and triangular pivot counts passed for sides 4, 6, 9")


def tail_moment(t):
    # Sum 2^-n * (1-2^(-n-2))^t exactly.
    return sum(F((-1)**j*comb(t, j), 4**j*(2**(j+1)-1))
               for j in range(t+1))


def solve(rows):
    n = len(rows)
    for i in range(n):
        j = next(j for j in range(i, n) if rows[j][i])
        rows[j], rows[i] = rows[i], rows[j]
        a = rows[i][i]
        rows[i] = [b/a for b in rows[i]]
        for j in range(n):
            if i != j:
                a = rows[j][i]
                rows[j] = [b-a*c for b, c in zip(rows[j], rows[i])]
    return [line[-1] for line in rows]


def test_poisson():
    for times in (list(range(7)), [0, 2, 9, 12]):
        diffs = sorted({abs(a-b) for a, b in product(times, repeat=2)})
        nodes = [F(1, 2**(j+1)) for j in range(len(diffs))]
        corr = solve([[x**t for x in nodes]+[tail_moment(t)] for t in diffs])
        alpha = 1/(2*max(map(abs, corr)))
        new = [1-alpha*c for c in corr]
        assert min(new) >= F(1, 2)
        def difference(t):
            return sum((w-1)*x**t for x, w in zip(nodes, new))+alpha*tail_moment(t)
        for mask in range(1, 1 << len(times)):
            ids = [t for i, t in enumerate(times) if mask & (1 << i)]
            assert difference(max(ids)-min(ids)) == 0
        assert difference(max(diffs)+1) != 0
        print("Exact counts, all", 2**len(times)-1,
              "nonempty log generating coefficients matched at", times)


def simpson(fun, upper, count):
    assert count > 0 and count % 2 == 0
    total = fun(0.0)+fun(upper)
    for j in range(1, count):
        total += (4 if j % 2 else 2)*fun(j*upper/count)
    return total*upper/(3*count)


def test_tunneling():
    # Separate the transverse zero frequency after Poisson summation.
    # This is floating-point quadrature and is not an interval proof.
    def continuum(m, count):
        radii = {}
        for x, y in product(range(-m, m+1), repeat=2):
            if x or y:
                radii[x*x+y*y] = radii.get(x*x+y*y, 0)+1
        delta = []
        for n in range(1, m+1):
            w = 0
            for r2, mult in radii.items():
                a = pi*pi*n*n*r2
                w += mult*simpson(
                    lambda u: exp(-u-a/u) if u else 0, 50, count)
            delta.append(w*pi/n**2)
        def integrand(x):
            t = pi*(1-cos(x))
            potential = t*(1-t/(2*pi))
            potential += 2/pi**2*sum(v*(1-cos((n+1)*t))
                                    for n, v in enumerate(delta))
            return pi*sin(x)*sqrt(max(0, potential))
        return simpson(integrand, pi, count)
    def lattice(n, count):
        transverse = {}
        for i, j in product(range(n), repeat=2):
            key = tuple(sorted((min(i, n-i), min(j, n-j))))
            transverse[key] = transverse.get(key, 0)+1
        rows = [(sin(pi*i/n)**2+sin(pi*j/n)**2, mult)
                for (i, j), mult in transverse.items()]
        def spectrum(t):
            total = 0
            for i in range(n):
                x = sin((2*pi*i+t)/(2*n))**2
                total += sum(2*mult*asinh(sqrt(x+y)) for y, mult in rows)
            return total
        base = spectrum(0)
        def integrand(x):
            delta = spectrum(pi*(1-cos(x)))-base
            assert delta >= -1e-8
            return pi*sin(x)*sqrt(n*max(0, delta))
        return simpson(integrand, pi, count)
    limit = continuum(6, 1024)
    assert abs(continuum(5, 512)-limit) < 1e-8
    # Historical value S=12.4637... in van Baal and Koller, p. 332.
    assert abs(2*limit-12.4637) < 0.00005
    samples = [(n, lattice(n, 128)) for n in (4, 8, 16, 32)]
    err = [n*n*abs(value-limit) for n, value in samples]
    assert err[-1] < 50 and abs(err[-1]-err[-2]) < err[-2]*0.2
    print("SU(2) finite-torus actions", [(n, round(value, 8)) for n, value in samples])
    print("Quadrature, 2 I_infinity =", round(2*limit, 9),
          "scaled errors", [round(e, 5) for e in err])


if __name__ == "__main__":
    test_spectrum()
    test_strong()
    test_peeling()
    test_bianchi()
    test_pivots()
    test_poisson()
    test_tunneling()

