"""Finite adversarial checks for investigations/geometry.md, Python 3 stdlib only.

No quadrature or random test certifies an infinite-volume assertion.  The
finite moment identities in the last test are checked over the rationals.
"""
from fractions import Fraction as Q
from itertools import product
from math import atan2, cos, exp, pi, prod, sin, sqrt
from random import Random


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def norm2(a):
    return dot(a, a)


def normalize(x):
    r = sqrt(norm2(x))
    return tuple(t / r for t in x)


def quat(a, b):
    s, x, y, z = a
    t, u, v, w = b
    return (s*t-x*u-y*v-z*w, s*u+x*t+y*w-z*v,
            s*v+y*t+z*u-x*w, s*w+z*t+x*v-y*u)


def inv(a):
    s, x, y, z = a
    return s, -x, -y, -z


def adj(a, x):
    return quat(quat(a, (0., *x)), inv(a))[1:]


def shift(x, i, step, n):
    return tuple((v + (step if k == i else 0)) % n for k, v in enumerate(x))


def face(U, x, i, j, sj, n):
    """Square with first step +i and second step sj*j."""
    y, z = shift(x, i, 1, n), shift(x, j, sj, n)
    s, t = (U[y, j], U[x, j]) if sj == 1 else (
        inv(U[shift(y, j, -1, n), j]), inv(U[z, j]))
    return quat(quat(U[x, i], s), inv(quat(t, U[z, i])))


def coisometry(colors):
    # Newton polar iteration. The returned list contains columns of F.
    r = sqrt(sum(norm2(a) for a in colors))
    F = [tuple(x / r for x in a) for a in colors]
    for _ in range(50):
        gram = [[sum(a[i] * a[j] for a in F) for j in range(3)]
                for i in range(3)]
        if sum((gram[i][j] - (i == j))**2
               for i, j in product(range(3), repeat=2)) < 1e-28:
            return F
        F = [tuple((3*a[i] - dot(row, a))/2 for i, row in enumerate(gram))
             for a in F]
    raise AssertionError("singular frame or polar iteration did not converge")


def frame(U, x, n):
    # A smaller test frame than the redundant one used for the probability bound.
    H = [face(U, x, i, j, s, n) for i in range(3)
         for j in range(i+1, 3) for s in (-1, 1)]
    V = [quat(h, inv(H[(i+1) % len(H)])) for i, h in enumerate(H)]
    return coisometry([tuple(h[0] * a for a in h[1:]) for h in V])


def edge_records(U, sites, n):
    F = {x: frame(U, x, n) for x in sites}
    return [dot(a, adj(u, b)) for (x, i), u in U.items()
            for a in F[x] for b in F[shift(x, i, 1, n)]]


def plaquettes(U, sites, n):
    return [face(U, x, i, j, 1, n) for x in sites
            for i in range(3) for j in range(i+1, 3)]


def test_frame():
    rng = Random(46373)

    def haar():
        return normalize([rng.gauss(0, 1) for _ in range(4)])

    n, beta = 4, .004
    sites = list(product(range(n), repeat=3))
    # Rejection sampling using 0 <= W <= 2. No finite-chain stationarity claim.
    for trial in range(1, 10001):
        U = {(x, i): haar() for x in sites for i in range(3)}
        action = sum(1 - h[0] for h in plaquettes(U, sites, n))
        if rng.random() <= exp(-beta*action):
            break
    else:
        raise AssertionError("rejection sampler exhausted")
    g = {x: haar() for x in sites}
    rotated = {(x, i): quat(quat(g[x], u), inv(g[shift(x, i, 1, n)]))
               for (x, i), u in U.items()}
    R = edge_records(U, sites, n)
    err = max(abs(a - b) for a, b in zip(R, edge_records(rotated, sites, n)))
    assert err < 1e-12, err

    twist = {(x, i): tuple(-v for v in u)
             if i == 0 and x[0] == 0 and x[1] < n//2 else u
             for (x, i), u in U.items()}
    assert R == edge_records(twist, sites, n)
    changed = sum(dot(a, b) < 0 for a, b in zip(
        plaquettes(U, sites, n), plaquettes(twist, sites, n)))
    assert changed == 2*n, changed

    # X is the left gradient of the real Wilson plaquette action.
    X = {}
    for x, i in U:
        incident = [face(U, x, i, j, s, n)
                    for j in range(3) if i != j for s in (-1, 1)]
        X[x, i] = tuple(sum(h[k] for h in incident) for k in (1, 2, 3))
    divergence = {x: [0.]*3 for x in sites}
    for (x, i), u in U.items():
        y = shift(x, i, 1, n)
        incoming = adj(inv(u), X[x, i])
        for k in range(3):
            divergence[x][k] += X[x, i][k]
            divergence[y][k] -= incoming[k]
    assert max(norm2(v) for v in divergence.values()) < 1e-24

    def displaced(t):
        V = {}
        for e, u in U.items():
            r = sqrt(norm2(X[e]))
            V[e] = quat((cos(t*r), *(sin(t*r)*a/r for a in X[e])), u)
        return edge_records(V, sites, n)

    ratios = []
    for step in (1e-5, 5e-6):
        derivative = [(a - b)/(2*step)
                      for a, b in zip(displaced(step), displaced(-step))]
        # ||ad X||_HS^2 = 8||X||^2 in the quaternion convention.
        ratios.append(norm2(derivative)/(8*sum(norm2(x) for x in X.values())))
    assert min(ratios) > 1
    assert abs(ratios[0] / ratios[1] - 1) < 1e-6
    print(f"SU(2) Wilson 4^3 beta={beta}, accepted draw {trial}, "
          f"gauge error {err:.2e}, dR^2/(8 X^2)={ratios[-1]:.8f}, "
          f"changed faces {changed}")


def solve(matrix, b):
    n = len(b)
    a = [list(row) + [v] for row, v in zip(matrix, b)]
    for j in range(n):
        p = max(range(j, n), key=lambda i: abs(a[i][j]))
        a[j], a[p] = a[p], a[j]
        pivot = a[j][j]
        assert abs(pivot) > 1e-9
        a[j] = [x / pivot for x in a[j]]
        for i in range(n):
            if i != j:
                c = a[i][j]
                a[i] = [x-c*y for x, y in zip(a[i], a[j])]
    return [row[-1] for row in a]


def legendre(m):
    for k in range(1, m+1):
        x = cos(pi * (k-.25)/(m+.5))
        for _ in range(20):
            p, q = 1., x
            for j in range(2, m+1):
                p, q = q, ((2*j-1)*x*q-(j-1)*p)/j
            dp = m * (x*q - p)/(x*x-1)
            dx = q / dp
            x -= dx
            if abs(dx) < 1e-15:
                break
        yield x, 2/((1-x*x)*dp*dp)


def quadrature(n, m, freq):
    # Haar SU(2) projected onto its first two real coordinates is uniform
    # on the disk. The six Wilson staples are five identities and one
    # quaternion oriented so Re(X S)=5*x+y. beta=0.4.
    ys = list(legendre(m))
    points = []
    for j in range(1, n+1):
        t = pi*j/(n+1)
        x, radius = cos(t), sin(t)
        trig = [sin(freq*x), cos(freq*x), sin(2*freq*x), cos(2*freq*x)]
        for y0, w in ys:
            y = radius*y0
            basis = (1., x, y)
            weight = w*radius**2/(n+1) * exp(.4*(5*x + y))
            points.append((weight, basis, freq*x, [c*p for c in trig for p in basis]))
    return points


def moments(points, coeff, jacobian):
    m = [0.]*12
    J = [[0.]*12 for _ in range(12)]
    total = 0.
    for w, basis, phase, phi in points:
        total += w
        a = phase + dot(phi, coeff)
        values = [cos(a), sin(a), cos(2*a), sin(2*a)]
        deriv = [-values[1], values[0], -2*values[3], 2*values[2]]
        for i, val in enumerate(values):
            for j, p in enumerate(basis):
                k = 3*i+j
                m[k] += w*p*val
                if jacobian:
                    d = w*p*deriv[i]
                    row = J[k]
                    for l in range(12):
                        row[l] += d*phi[l]
    return [x/total for x in m], [[x/total for x in row] for row in J]


def test_phase():
    # Degree one. The other two component moments vanish by symmetry.
    freq = 36.
    grid = quadrature(280, 14, freq)
    c = [0.]*12
    for i in range(9):
        m, J = moments(grid, c, True)
        error = max(map(abs, m))
        if i == 0:
            original = error
        if error < 1e-13:
            break
        c = [x-y for x, y in zip(c, solve(J, m))]
    fine, _ = moments(quadrature(487, 20, freq), c, False)
    residual = max(map(abs, fine))
    assert original > 1e-4 and residual < 1e-11, (original, residual)
    print(f"noncentral Wilson one-link law, Fourier residual "
          f"{original:.3e} -> {residual:.3e} on independent finer grid")


def test_hidden():
    # Rational character test on Z/12: weights see the residue mod 3,
    # the angle sees the residue mod 4. Any two of three chords are exposed.
    cosine = (1, 0, -1, 0)
    weights = (Q(1, 2), Q(2), Q(3, 2))
    count = 0
    for a, b in product(range(4), repeat=2):
        for missing in range(3):
            table = []
            for s in range(12):
                z = [a, b]
                z.insert(missing, s)
                table.append((weights[s % 3], cosine[sum(z) % 4]))
            for power, target in enumerate((1, 0, Q(1, 2))):
                assert sum(w*x**power for w, x in table) == target*sum(w for w, _ in table)
                count += 1
    # Deliberate negative control: reveal all three phases.
    assert cosine[(0+0+0) % 4] != 0
    # Exact (9) with N=3 and tanh(A / sqrt(3)) = 1/2.
    signs = list(product((-1, 1), repeat=3))
    vals = {}
    for y in product(cosine, repeat=3):
        S = Q(0)
        for sigma in signs:
            a = sum(sigma)
            t = {3: Q(13, 14), 1: Q(1, 2), -1: Q(-1, 2), -3: Q(-13, 14)}[a]
            for si, yi in zip(sigma, y):
                t *= Q(1+si*yi, 2)
            S += t
        assert S == Q(5, 14)*sum(y) - Q(1, 7)*y[0]*y[1]*y[2]
        vals[S] = vals.get(S, Q(0)) + Q(1, 64)
    assert sum(p*x for x, p in vals.items()) == 0
    v = sum(p*x*x for x, p in vals.items())
    assert v == Q(19, 98)
    u, d0 = Q(4, 5), Q(3, 4)
    t = u**3 * v**2
    edge, marker = {}, {}
    for s, h in product((-1, 1), repeat=2):
        edge[s, h] = sum(p*q*(1+u*s*x)*(1+u*h*y)*(1+u*x*y)
                         for x, p in vals.items() for y, q in vals.items())
        assert edge[s, h] == 1+t*s*h
        marker[s] = sum(p*x*(1+d0*s*x) for x, p in vals.items())
        assert marker[s] == d0*v*s
    # Direct finite four-site spin sum, one bond pair per edge.
    for n in range(4):
        Z, cov = Q(0), Q(0)
        for s in product((-1, 1), repeat=4):
            p = Q(1)
            for i in range(4):
                p *= edge[s[i], s[(i+1) % 4]]
            Z += p
            cov += p * marker[s[0]] * marker[s[n]]
        assert cov/Z == d0**2*v**2*(t**n + t**(4-n))/(1+t**4)
    print(f"exact rational checks: {count} exposed-bundle moments, "
          f"v={v}, all pair weights and 4 marker correlations")


def test_face_order():
    """Verify the corner eliminations in (6k), including parallel edges."""
    shapes, pivots, negative = 0, 0, 0
    for d in (3, 4):
        for dims in product((2, 3, 4), repeat=d):
            shapes += 1
            cells = list(product(*(range(k) for k in dims)))
            E = [(x, j) for x in cells for j in range(d)]
            tree, bare, pairs = set(), set(), {}
            for x, j in E:
                valid = [i for i in range(d)
                         if (x[i] != dims[i]-1 if i == j else x[i] != 0)]
                if not valid:
                    bare.add((x, j))
                elif valid[0] == j:
                    tree.add((x, j))
                else:
                    i = valid[0]
                    y = shift(x, i, -1, dims[i])
                    z = shift(y, j, 1, dims[j])
                    square = {(x, j), (y, j), (y, i), (z, i)}
                    assert len(square) == 4
                    pairs[x, j] = square
            assert len(tree) == prod(dims)-1 and len(bare) == d
            assert len(pairs) == (d-1)*prod(dims)+1-d
            assert len({frozenset(face) for face in pairs.values()}) == len(pairs)

            def key(edge):
                x, j = edge
                return x[j] == dims[j]-1, sum(x)-x[j]

            for edge, square in pairs.items():
                for other in square-{edge}:
                    if other in pairs:
                        assert key(other) < key(edge), (dims, edge, other)
                        if key(other)[1] >= key(edge)[1]:
                            negative += 1
            pivots += len(pairs)
    assert negative > 0, "the test must detect the omitted wrap bit"
    print(f"corner integration: {shapes} product tori, {pivots} pivots, "
          f"{negative} invalid dependencies if the wrap bit is omitted")


def test_interpolation():
    """The branch cut gives a deliberate pointwise failure near -I."""
    rng = Random(9751)

    def logarithm(a):
        s = sqrt(norm2(a[1:]))
        t = atan2(s, a[0])
        return tuple(t*x/s for x in a[1:])

    def axis(a):
        return cos(a), sin(a), 0., 0.

    ratios = []
    for t in (.2, .05, .01):
        tot = 0.
        for _ in range(10000):
            H = normalize([rng.gauss(0, 1) for _ in range(4)])
            left, right = logarithm(H), logarithm(quat(H, axis(t)))
            tot += sum((a-b)**2 for a, b in zip(left, right))
        ratios.append(tot / (10000*t*t))
        H = axis(pi - t/2)
        L, R = logarithm(H), logarithm(quat(H, axis(t)))
        assert sum((a-b)**2 for a, b in zip(L, R)) > 30
    assert 1 < min(ratios) and max(ratios) < 20, ratios
    print("Haar-averaged SU(2) logarithm squared quotient:",
          " ".join(f"{r:.3f}" for r in ratios))


def test_ramp():
    """Direct Wilson action checks on the coherent field used in Theorem 3G."""
    def a(t):
        return cos(t), sin(t), 0., 0.

    def b(t):
        return cos(t), 0., sin(t), 0.

    def defect(x, y):
        return 1 - quat(quat(x, y), inv(quat(y, x)))[0]

    def power(g, n):
        p = (1., 0., 0., 0.)
        for _ in range(n):
            p = quat(p, g)
        return p

    costs = []
    for ell in range(2, 65):
        t = .5 / ell
        x, y = a(t), b(t)
        big = defect(power(x, ell), power(y, ell))
        assert abs(big - 2*sin(.5)**4) < 1e-12
        assert abs(defect(power(x, ell), power(x, ell))) < 1e-12
        small = defect(x, y)
        assert abs(small - 2*sin(t)**4) < 1e-14
        assert .10 < small * ell**4 < .13
        # Per spatial site, two changing temporal faces and one magnetic face.
        temporal = 2*ell*(1-cos(t/ell))
        magnetic = sum(defect(a(t*j/ell), b(t*j/ell))
                       for j in range(1, ell+1))
        ramp = (temporal + magnetic) * ell**3
        assert .255 < ramp < .35
        costs.append(ramp)
        # Squared-distance mismatch lower bound versus the identity gauge.
        assert 2*big / (8*ell**2) <= 4*(1-cos(t))
    print(f"coherent SU(2) fields, ell=2..64: scaled ramp action "
          f"{min(costs):.6f}..{max(costs):.6f}")


def test_compression():
    # Pointwise kernel order in (6s) cannot simply be read as form order.
    T = ((4, 1, 1), (1, 4, 1), (1, 1, 1))
    ratio = max(Q(T[i][2]*T[2][j], dot(T[i], T[j]))
                for i, j in product(range(3), repeat=2))
    assert ratio == Q(1, 3)
    signed = (-1, -1, 5)
    image = tuple(dot(row, signed) for row in T)
    assert image == (0, 0, 3)
    assert image[2]**2 > ratio*norm2(image)
    # Taking absolute values first restores precisely the valid comparison.
    for f in product(range(-3, 4), repeat=3):
        Tf = [dot(row, f) for row in T]
        T_abs_f = [dot(row, [abs(x) for x in f]) for row in T]
        assert Tf[2]**2 <= ratio*norm2(T_abs_f)
    # Disjoint privately varied chords of the growing three-dimensional list.
    loops = []
    for v in product(range(4), repeat=3):
        p = tuple(3*z for z in v)
        stem = [((x, 0, 0), 0) for x in range(p[0])]
        stem += [((p[0], y, 0), 1) for y in range(p[1])]
        stem += [((p[0], p[1], z), 2) for z in range(p[2])]
        private = ((p[0], p[1]+1, p[2]), 0)
        square = [(p, 0), ((p[0]+1, p[1], p[2]), 1), private, (p, 1)]
        loops.append((private, stem+square+stem[::-1]))
    for e, _ in loops:
        assert sum(path.count(e) for _, path in loops) == 1
    print("compression: 343 signed inputs, invalid form-order mutation, 64 private chords")


def test_orbit_weights():
    # The quaternion group integrates all degree <= 2 polynomials of one
    # unit quaternion exactly. For the linear positive test weight on a
    # four-cycle this also checks actual product Haar integration in SU(2).
    G = [tuple(sign * int(i == j) for j in range(4))
         for i in range(4) for sign in (1, -1)]
    assert all(sum(g[i] * g[j] for g in G) == 2*(i == j)
               for i, j in product(range(4), repeat=2))
    identity = G[0]
    weights = {}
    for h in G:
        X = (identity, identity, identity, h)
        profiles = []
        for g in product(G, repeat=4):
            transformed = [quat(quat(g[i], X[i]), inv(g[(i+1) % 4])) for i in range(4)]
            profiles.append(prod(2 + a[0] for a in transformed))
        Z = Q(sum(profiles), len(profiles))
        assert Z == 16 + Q(h[0], 64)
        assert sum(Q(p, Z) for p in profiles) == len(profiles)
        weights[h] = Z
    assert len(set(weights.values())) == 3
    # Dropping the denominator changes the relative weight of two orbits.
    assert weights[G[0]] != weights[G[1]]
    print("orbit normalization: 32768 quaternion gauges, rectified and unrectified weights")


if __name__ == "__main__":
    test_frame()
    test_phase()
    test_hidden()
    test_face_order()
    test_interpolation()
    test_ramp()
    test_compression()
    test_orbit_weights()
