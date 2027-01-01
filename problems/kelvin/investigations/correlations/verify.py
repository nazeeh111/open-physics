"""Exact local checks of multicut.md and obstruction.md. Python standard library.
Run with assertions enabled and -B. No use of a numeric solver or sampling.
"""
import ast
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from pathlib import Path

if not __debug__:
    raise RuntimeError('Verification requires assertions. Disable Python optimization.')
ROOT = Path(__file__).resolve().parents[2]


def partitions(size, prefix=(0,)):
    if len(prefix) == size:
        yield prefix
    else:
        for value in range(max(prefix) + 2):
            yield from partitions(size, prefix + (value,))


def surplus(a, b, c):
    return (a != b) + (b != c) - (a != c)


def chords():
    rows, sole, triples = 0, set(), 0
    for p in partitions(7):
        rows += 1
        y, x, g = p[:3], p[3:6], p[6]
        tests = [surplus(x[(i+1) % 3], y[i], x[(i+2) % 3]) for i in range(3)]
        tests += [surplus(x[i], g, y[i]) for i in range(3)]
        different = len(set(y)) == 3
        triples += different
        assert min(tests) >= 0 and sum(tests) >= different
        if different and sum(tests) == 1:
            sole.add(tests.index(1))
    assert rows == 877 and sole == set(range(6))
    print("seven-point partitions", rows, "tricolored", triples, "necessary tests", len(sole))


# Integer axial coordinates in a basis at 60 degrees.
def norm2(p):
    a, b = p
    return a*a+a*b+b*b


def sub(p, q):
    return p[0]-q[0], p[1]-q[1]


def dist2(p, q):
    return norm2(sub(p, q))


def radius(p):
    return max(abs(p[0]), abs(p[1]), abs(sum(p)))


def hexagon(n):
    sites = {p for p in product(range(-n, n+1), repeat=2) if radius(p) <= n}
    boundary = sorted(p for p in sites if radius(p) == n)
    assert len(boundary) == 6*n and len(sites) == 3*n*(n+1)+1
    pairs = 0
    for p, q in combinations(boundary, 2):
        twice_dot = norm2(p)+norm2(q)-dist2(p, q)
        if twice_dot < 0 and twice_dot**2 >= norm2(p)*norm2(q):
            pairs += 1
            assert 4*dist2(p, q) >= 9*n*n
    # List elementary triangles by traversing their unique horizontal edge.
    mids, centroids, other, points = set(), set(), set(), set(sites)
    for a, b in sites:
        for third in ((a, b+1), (a+1, b-1)):
            y = [(a, b), (a+1, b), third]
            if not sites.issuperset(y):
                continue
            g3 = tuple(map(sum, zip(*y)))
            assert any(v % 3 for v in g3)
            centroids.add(g3)
            x = [sub(g3, (2*c, 2*d)) for c, d in y]
            points.update(x)
            for i in range(3):
                v, w = sorted((x[(i+1) % 3], x[(i+2) % 3]))
                assert sub(y[i], v) == sub(w, y[i]) and dist2(v, w) == 4
                mids.add((v, y[i], w))
                xx, yy = (tuple(3*t for t in p) for p in (x[i], y[i]))
                assert (dist2(xx, g3), dist2(g3, yy), dist2(xx, yy)) == (12, 3, 27)
                other.add((xx, g3, yy))
    assert len(points-sites) == 6*n and len(centroids) == 6*n*n
    assert len(mids) == 9*n*n+9*n-3 and len(other) == 18*n*n
    assert len(points)+len(centroids) == 9*n*n+9*n+1
    assert F(57735027, 10**8)**2 > F(1, 3)
    step = F(4, 3*n)
    upper = (len(mids)+len(other)*F(57735027, 10**8))*F(3, 8)*step**3
    assert upper < {18:F(982, 1000), 27:F(650, 1000)}[n]
    if n == 27:
        assert upper+F(18*n*n+3*(len(mids)+len(other)), 210000) < 1
    print("hexagon", n, "points", len(points)+len(centroids),
          "boundary pairs", pairs, "midpoints", len(mids),
          "centroid tests", len(other), "ball RHS <", upper)


def integral(poly, lo, hi, power):
    return sum(F(c, j+power+1)*(hi**(j+power+1)-lo**(j+power+1))
               for j, c in enumerate(poly))


H = ((0, F(27*8, 32), F(27*6, 32), F(-27*3, 32)),
     (F(-9*16*6, 32), F(9*(16*9+8*6), 32), F(-9*(8*9+6), 32), F(9*9, 32)))


def bernstein(poly, lo, hi):
    # Substitute x=lo+(hi-lo)y, then convert power coefficients on [0,1].
    d = len(poly)-1
    powers = [sum(poly[j]*comb(j, i)*lo**(j-i)*(hi-lo)**i for j in range(i, d+1))
              for i in range(d+1)]
    return [sum(F(comb(j, i), comb(d, i))*powers[i] for i in range(j+1))
            for j in range(d+1)]


def moments(power):
    mu = integral((0, F(1, 2)), 0, 2, power)
    nu = integral((0, F(1, 2), 3, F(-3, 2)), 0, 2, power)
    sigma = sum(integral(p, 2*j, 2*j+2, power+1) for j, p in enumerate(H))
    sigma /= 2*3**(power+2)
    k = mu+(2-2**power)*nu+(1+2**power-3**power)*sigma
    return mu, nu, sigma, k


def eighth_root(x):
    """Outward rational bracket of the nonnegative eighth root."""
    lo, hi = F(0), max(F(1), x)
    for _ in range(90):
        midpoint = (lo+hi)/2
        if midpoint**8 > x:
            hi = midpoint
        else:
            lo = midpoint
    return lo, hi


def total_moment():
    """Integrate t^(9/8) k(t) by polynomial pieces with exact enclosures."""
    pieces = (
        ((0, F(1, 2)), 0, 2, 1, 1),
        ((0, F(1, 2), 3, F(-3, 2)), 0, 2, 1, 2),
        ((0, F(1, 2), 3, F(-3, 2)), 0, 2, 2, -1),
    )
    for j, p in enumerate(H):
        sigma = (0,) + tuple(c*F(3**l, 2) for l, c in enumerate(p))
        for scale, sign in ((1, 1), (2, 1), (3, -1)):
            pieces += ((sigma, F(2*j, 3), F(2*j+2, 3), scale, sign),)
    lower, upper = F(0), F(0)
    for poly, left, right, scale, coeff in pieces:
        for x, direction in ((F(left), -1), (F(right), 1)):
            # Integrate t^(9/8) p(t) dt, with multiplier scale^(9/8).
            rational = coeff*direction*scale*sum(
                c*x**(l+2)/F(8*l+17, 8) for l, c in enumerate(poly))
            pair = [rational*y for y in eighth_root(scale*x)]
            lower += min(pair)
            upper += max(pair)
    assert F(14853, 100000) < lower < upper < F(14854, 100000)
    return F(14853, 100000), F(14854, 100000)


def arctan_bounds(denominator):
    subtotal = sum(F((-1)**i, (2*i+1)*denominator**(2*i+1)) for i in range(12))
    return subtotal, subtotal+F(1, 25*denominator**25)


def mixed_energy(m, coefficients, perimeter):
    """Certify graph energy for one actual assignment, including the tail."""
    # Take a/h=2^(-40), so eps=(a/h)^(1/8) is exact.
    eps = F(1, 32)
    p, q = arctan_bounds(5), arctan_bounds(239)
    pi_bracket = (16*p[0]-4*q[1], 16*p[1]-4*q[0])
    values, upper_bounds = [], []
    for total, pi in product(total_moment(), pi_bracket):
        # Below h, integrate each term of d(r) against J_a(r) analytically.
        # Above h, 0 <= d(r) <= 1 makes an explicit remainder sufficient.
        value = 0
        for j, c in enumerate(coefficients, 1):
            radial = F(3*m, 8*j-9)*(eps*total-eps**(8*(j-1))*moments(j)[3])
            assert radial > 0
            value += c*radial/(1 if j == 1 else pi)
        values.append(value)
        upper_bounds.append(value+m*eps*total/3)
    # Bounds are affine in each variable taken separately (use 1/pi).
    lo = min(values)
    hi = min(perimeter, max(upper_bounds))
    assert 0 < lo <= hi and hi-lo < F(1, 75)
    grid = 10**6
    print("mixed energy at a/h=2^-40, scaled by 10^6, in",
          (lo*grid//1, -((-hi*grid)//1)))


def check_radial():
    assert bernstein(H[0], 0, 2) == [0, F(9, 2), F(63, 4), F(27, 2)]
    assert bernstein(H[1], 2, 4) == [F(27, 2), F(45, 4), 0, 0]
    assert min(bernstein([F(11, 4), F(45, 4), F(-93, 16)], 0, 2)) >= 2
    # Each expression is a polynomial of degree at most three per interval.
    for w in (F(i, 4) for i in range(17)):
        if w <= 2:
            p_a, p_c = w*(3-w)/48, 1-w/4-w*w/24
        else:
            p_a, p_c = (4-w)**2*(w-1)/(48*w), (4-w)**2*(w+2)/(24*w)
        h = sum(c*w**j for j, c in enumerate(H[int(w > 2)]))
        assert h == 108*w*p_a+F(27, 4)*w*p_c
    assert moments(0) == (1, 3, 3, 7)
    assert moments(1) == (F(4, 3), F(56, 15), F(13, 6), F(4, 3))
    assert moments(2)[1:3] == (F(26, 5), F(26, 15))
    assert F(26, 15)**9 < F(410, 300)**16
    assert F(26, 45)**9 < F(221, 300)**16
    assert 2**17 > (F(139, 100)*F(25, 8))**8
    assert F(2181, 1000)**8 < 2**9 < F(2182, 1000)**8
    assert 3**9 < F(3443, 1000)**8
    margin = F(139, 100)-F(182, 1000)*F(410, 100)-F(262, 1000)*F(221, 100)
    assert margin > F(6, 100)
    print("signed radial moments", [str(moments(j)[3]) for j in range(4)],
          "cumulative tail moment >", margin)


def clocks():
    # Finite regression on simplex faces and interior, including zeros.
    pts = [(F(i, 8), F(j, 8), F(8-i-j, 8)) for i in range(9) for j in range(9-i)]
    rows = 0
    for a, b in product(pts, repeat=2):
        common = 0
        for i in range(3):
            if a[i]*b[i]:
                common += a[i]*b[i]/sum(max(a[i]*b[j], a[j]*b[i]) for j in range(3))
        bound = sum(abs(a[i]*b[j]-a[j]*b[i]) for i, j in combinations(range(3), 2))
        assert 0 <= 1-common <= bound
        assert sum((1-2*a[i])*b[i]*(1-b[i]) for i in range(3)) == sum(
            2*b[i]*b[j]*(1-a[i]-a[j]) for i, j in combinations(range(3), 2))
        rows += 1
    print("exponential clock probability pairs", rows)


def a15_grid(m):
    # Read the project's actual doubled site offsets without importing its code.
    tree = ast.parse((ROOT/"proofs"/"exact.py").read_text())
    sites, = (ast.literal_eval(node.value) for node in tree.body
              if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name)
              and node.targets[0].id == 'O')
    assert len(sites) == 8
    # Voxel centers, periodic squared distances and t=1.26 rational power weights.
    scores = {}
    for p in product(range(2*m), repeat=3):
        scores[p] = [100*sum(((2*a+1-m*b+2*m) % (4*m)-2*m)**2 for a, b in zip(p, site))
                     + (4*m*m if i >= 2 else 0) for i, site in enumerate(sites)]
    labels = {p:min(range(8), key=row.__getitem__) for p, row in scores.items()}
    counts = Counter(labels.values())
    moves = 0
    while max(counts.values()) > m**3:
        under = [i for i in range(8) if counts[i] < m**3]
        cost, p, new = min((scores[p][i]-scores[p][old], p, i)
                           for p, old in labels.items() if counts[old] > m**3 for i in under)
        counts[labels[p]] -= 1
        labels[p] = new
        counts[new] += 1
        moves += 1
    assert set(Counter(labels.values()).values()) == {m**3}
    print("A15 voxel labels", len(labels), "cap", m**3, "repairs", moves)
    return labels


def grid_test(m, labels, name):
    # d(r) = c1*(r/h) + [c2*(r/h)^2 + c3*(r/h)^3]/pi for r<=h.
    # All 26 neighboring shifts are counted, with half the interior grid edge
    # represented on each oriented side. Shape and cap tests are exact.
    totals = Counter()
    for shift in product((-1, 0, 1), repeat=3):
        degree = sum(map(abs, shift))
        if degree:
            totals[degree] += sum(labels[tuple((a+b) % (2*m) for a, b in zip(p, shift))] != old
                                  for p, old in labels.items())
    x, y, z = [F(totals[k], len(labels)*comb(3, k)*2**k) for k in range(1, 4)]
    c1, c2, c3 = F(3, 2)*x, 2*y-4*x, (3*x-3*y+z)/4
    if name == "cubes":
        assert (c1*m, c2*m**2, c3*m**3) == (F(3, 2), -2, F(1, 4))
    # The signed test is supported through 4s. Hence s=h/4 fits this branch.
    def test(index):
        base = 3*m*c1*moments(1)[index]
        correction = 3*m*(c2*moments(2)[index]/4+c3*moments(3)[index]/16)
        return base, correction
    base, n_corr = test(0)
    q_base, q_corr = test(3)
    assert base == q_base == 6*m*x and -3*base < n_corr < 0 < q_corr
    print(name, "P", base, "N_(h/4)", base, "+", n_corr, "/pi",
          "Q_(h/4)", base, "+", q_corr, "/pi")
    mixed_energy(m, (c1, c2, c3), base)


if __name__ == '__main__':
    chords()
    hexagon(18)
    hexagon(27)
    check_radial()
    clocks()
    scale = 8
    cube_grid = {p:tuple(t//scale for t in p) for p in product(range(2*scale), repeat=3)}
    grid_test(scale, cube_grid, "cubes")
    grid_test(scale, a15_grid(scale), "A15")
