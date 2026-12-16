#!/usr/bin/env python3
"""Determinant and compact square checks for the Wilson thermal window.

Only the standard library is used. All linear determinant tests are exact.
The U(1) square computation uses floating point and checks the effect of
increasing both Fourier cutoff and integration grid.
"""
from fractions import Fraction
from itertools import combinations, product
from math import asinh, cos, exp, fsum, gcd, pi, prod, sqrt


def zeromat(m, n):
    return [[0]*n for _ in range(m)]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(row) for row in zip(*a)]


def multiply(a, b):
    columns = transpose(b)
    return [[sum(x*y for x, y in zip(row, col)) for col in columns] for row in a]


def subtract(a, b):
    return [[x-y for x, y in zip(u, v)] for u, v in zip(a, b)]


def inverse(a):
    size = len(a)
    m = [list(map(Fraction, row+extra)) for row, extra in zip(a, eye(size))]
    for i in range(size):
        assert m[i][i] > 0  # The input is a positive definite Gram matrix.
        m[i] = [v/m[i][i] for v in m[i]]
        for j in range(size):
            if i != j:
                m[j] = [x-m[j][i]*y for x, y in zip(m[j], m[i])]
    return [row[size:] for row in m]


def det(a):
    # Fraction-free elimination for a positive semidefinite integer matrix.
    a = [list(row) for row in a]
    last = 1
    for j in range(len(a)-1):
        pivot = a[j][j]
        if pivot == 0:
            return 0
        assert pivot > 0
        for i in range(j+1, len(a)):
            factor = a[i][j]
            for k in range(i, len(a)):
                x = a[i][k]*pivot-factor*a[j][k]
                value, remainder = divmod(x, last)
                assert remainder == 0
                a[k][i] = a[i][k] = value
        last = pivot
    return a[-1][-1]


def geometry(sides, periodic):
    # Distinct positive bonds are kept even in length-two periodic directions.
    sites = list(product(*(range(l) for l in sides)))
    number = {site: i for i, site in enumerate(sites)}
    dims = range(len(sides))

    def step(x, d):
        return tuple((s+int(d == j)) % sides[j] for j, s in enumerate(x))

    edges = {(x, d): None for x in sites for d in dims
             if periodic or x[d]+1 < sides[d]}
    edges = {edge: i for i, edge in enumerate(edges)}
    vertex = zeromat(len(edges), len(sites))
    tree = set()
    forest = set()
    roots = set()
    for (x, d), i in edges.items():
        y = step(x, d)
        vertex[i][number[x]], vertex[i][number[y]] = 1, -1
        if x[d] < sides[d]-1 and all(x[j] == 0 for j in dims if j > d):
            tree.add(i)
            if d != 0:
                forest.add(i)
    for x in sites:
        if all(a == 0 for a in x[1:]):
            roots.add(number[x])
    assert len(tree) == len(sites)-1
    assert len(forest) == len(sites)-len(roots)
    curl = []
    for x in sites:
        for i, j in combinations(dims, 2):
            if (x, i) in edges and (x, j) in edges:
                row = [0]*len(edges)
                row[edges[x, i]] += 1
                row[edges[step(x, i), j]] += 1
                row[edges[step(x, j), i]] -= 1
                row[edges[x, j]] -= 1
                curl.append(row)
    a = [row[1:] for row in vertex]
    assert not any(any(row) for row in multiply(curl, a))
    return a, curl, tree, forest, sorted(roots-{0})


def lattice_modes(sides, periodic):
    # Spectra are integral on the small grids used here.
    tables = ({2: (0, 4), 3: (0, 3, 3), 4: (0, 2, 4, 2)}
              if periodic else {2: (0, 2), 3: (0, 1, 3)})
    values = []
    for point in product(*(tables[k] for k in sides)):
        if periodic:
            mult = len(sides) if sum(point) == 0 else len(sides)-1
        else:
            mult = max(0, sum(v != 0 for v in point)-1)
        values.extend([sum(point)]*mult)
    return values


def oscillator_product(modes, period, shift=0):
    theta = {1: (0,), 2: (0, 4), 3: (0, 3, 3), 4: (0, 2, 4, 2)}
    return prod(v+shift+w for v in modes for w in theta[period])


def field_variables(links, period, fixed):
    # fixed(t) lists the spatial link coordinates fixed to zero at time t.
    book = [(t, j) for t in range(period) for j in links if j not in fixed(t)]
    idx = {pair: i for i, pair in enumerate(book)}
    return idx, len(book)


def gram(rows):
    n = len(rows[0])
    out = zeromat(n, n)
    for row in rows:
        nz = [(i, x) for i, x in enumerate(row) if x]
        for i, x in nz:
            for j, y in nz:
                out[i][j] += x*y
    return out


def rooted(sides, period):
    a, curl, tree, _, _ = geometry(sides, False)
    modes = lattice_modes(sides, False)
    links = range(len(a))
    rank = len(a[0])
    idx, base = field_variables(links, period, lambda t: tree)
    n = base+rank*period
    assert len(modes)+rank == len(links)
    assert n == len(links)*period
    rows = []
    for t in range(period):
        for j in links:
            row = [0]*n
            if j not in tree:
                row[idx[t, j]] -= 1
                row[idx[(t+1) % period, j]] += 1
            row[base+t*rank:base+(t+1)*rank] = a[j]
            rows.append(row)
        for face in curl:
            row = [0]*n
            for j in links:
                if j not in tree:
                    row[idx[t, j]] = face[j]
            rows.append(row)
    result = det(gram(rows))
    assert result == oscillator_product(modes, period)
    return result


def seam(sides, period):
    a, curl, _, forest, roots = geometry(sides, True)
    modes = lattice_modes(sides, True)
    links = range(len(a))
    rank = len(a[0])
    idx, base = field_variables(links, period, lambda t: forest if t == 0 else set())
    n = base+rank  # the common seam value is fixed to zero
    assert n == len(links)*period+len(roots)
    assert len(modes)+rank == len(links)
    coeff = multiply(inverse(gram(a)), transpose(a))
    transverse = subtract(eye(len(links)), multiply(a, coeff))
    assert multiply(transverse, transverse) == transverse
    assert transpose(transverse) == transverse
    scale = 1
    for row in coeff:
        for x in row:
            scale = scale*x.denominator//gcd(scale, x.denominator)
    rows = []
    for t in range(period):
        for j in links:
            row = [0]*n
            if (t, j) in idx:
                row[idx[t, j]] -= scale
            if ((t+1) % period, j) in idx:
                row[idx[(t+1) % period, j]] += scale
            if t == period-1:
                row[base:] = [scale*x for x in a[j]]
            rows.append(row)
        # Unit rather than infinitesimal pinning on transverse modes.
        for form in curl+transverse:
            row = [0]*n
            for j in links:
                if (t, j) in idx:
                    row[idx[t, j]] = int(scale*form[j])
            rows.append(row)
    # Extra forest roots must be included. Otherwise a static gradient
    # may shift the boxes at no cost.
    assert det(gram(rows)) == 0
    for root in roots:
        row = [0]*n
        for j in links:
            if (0, j) in idx:
                row[idx[0, j]] = int(scale*coeff[root-1][j])
        rows.append(row)
    result = Fraction(det(gram(rows)), scale**(2*n))
    assert result == oscillator_product(modes, period, 1)
    return result


def fourier(b, cutoff, grid):
    # Fourier coefficients of exp[-b(1-cos theta)] on the circle.
    angles = [2*pi*i/grid for i in range(grid)]
    samples = [exp(-b*(1-cos(x))) for x in angles]
    return [fsum(v*cos(k*x) for x, v in zip(angles, samples))/grid
            for k in range(cutoff+1)]


def square(beta, period, cutoff, grid):
    # A single compact U(1) square has one physical angle. The time kernel
    # in flux n has eigenvalue a_n**4. Compute the top eigenvalue in the
    # nonzero spectrum of K**(1/2) M_b K**(1/2).
    b = beta/(period*period)
    temporal = fourier(beta, cutoff, grid)
    spatial = fourier(b, 2*cutoff, grid)
    freq = list(range(-cutoff, cutoff+1))
    half = [(temporal[abs(i)]/temporal[0])**2 for i in freq]
    kernel = [[x*y*spatial[abs(i-j)] for j, y in zip(freq, half)]
              for i, x in zip(freq, half)]
    vec = [float(i == 0) for i in freq]
    for _ in range(25):
        new = [fsum(x*y for x, y in zip(row, vec)) for row in kernel]
        value = sqrt(fsum(x*x for x in new))
        change = max(abs(x-value*y) for x, y in zip(new, vec))
        vec = [x/value for x in new]
    assert change < 1e-11
    if period == 1:
        trace = fsum(row[i] for i, row in enumerate(kernel))
    else:
        assert period == 2
        trace = fsum(x*x for row in kernel for x in row)
        coarse = fourier(2*b, 0, grid)[0]*fsum(x**4 for x in half)
        assert trace < coarse
    return value, trace/value**period


def compact_test():
    checks = 0
    for r in (1, 2):
        omega = 2*asinh(1/r)
        target = (exp(-omega/2), 1/(1-exp(-r*omega)))
        old = (10.0, 10.0)
        for beta in (16, 64, 144):
            a = square(beta, r, 4*int(sqrt(beta)), 512)
            b = square(beta, r, 6*int(sqrt(beta)), 1024)
            assert max(abs(x-y) for x, y in zip(a, b)) < 1e-9
            errors = tuple(abs(x/y-1) for x, y in zip(b, target))
            assert all(x < y for x, y in zip(errors, old))
            old = errors
            print("square beta=%d period=%d relative errors %.4g %.4g"
                  % (beta, r, *errors))
            checks += 1
        assert max(old) < 0.01
    return checks



def twist(sides, period):
    # Two colors and one temporal seam, rotating X_0 by a quarter turn.
    # Gauge tree is fixed only at time zero in this comparison.
    a, curl, tree, _, _ = geometry(sides, False)
    modes = lattice_modes(sides, False)
    links = range(len(a))
    rank = len(a[0])
    idx, base = field_variables(links, period, lambda t: tree if t == 0 else set())
    stride = base+rank
    n = 2*stride
    rows = []
    for color in range(2):
        off = color*stride
        other = (1-color)*stride
        for t in range(period):
            for j in links:
                row = [0]*n
                if (t,j) in idx:
                    row[off+idx[t,j]] -= 1
                if t < period-1:
                    row[off+idx[t+1,j]] += 1
                else:
                    if (0,j) in idx:
                        row[other+idx[0,j]] += 2*color-1
                    row[off+base:off+stride] = a[j]
                rows.append(row)
            for face in curl:
                row = [0]*n
                for j in links:
                    if (t,j) in idx:
                        row[off+idx[t,j]] = face[j]
                rows.append(row)

    def twice_cosh(period, eigenvalue):
        # 2 cosh(omega)=2+eigenvalue with alpha=1.
        x, y = 2, 2+eigenvalue
        for _ in range(period):
            x, y = y, (2+eigenvalue)*y-x
        return x

    result = det(gram(rows))
    assert result == prod(twice_cosh(period, v)**2 for v in modes)
    assert result > oscillator_product(modes, period)**2
    return result


def spread():
    # Direct exact calculation of the seam cross term in both directions.
    count = 0
    for m in (1,2,3,7,11):
        for window in range(1,m+1):
            path = [Fraction((-1)**i*(i+2)**2, i+1) for i in range(m+1)]
            defect = Fraction(3,7)*path[0]+Fraction(-2,5)
            shifted = [x-Fraction(max(i-m+window,0),window)*defect
                       for i,x in enumerate(path)]
            assert shifted[0] == path[0] and shifted[-1] == path[-1]-defect
            energy = lambda p: sum((x-y)**2 for x,y in zip(p,p[1:]))
            change = energy(path)-energy(shifted)
            assert change == (2*defect*(path[-1]-path[-1-window])-defect**2)/window
            assert change == (2*defect*(shifted[-1]-shifted[-1-window])+defect**2)/window
            count += 1
    return count


def bridge():
    # Noncommuting S3 with strictly positive central weights. Exact checks
    # of the exchange, and a wrong-side alternative as negative control.
    from itertools import permutations
    group = list(permutations(range(3)))
    unit = tuple(range(3))

    def times(x,y):
        return tuple(x[i] for i in y)

    def inv(x):
        return tuple(x.index(i) for i in range(3))

    def diff(x,y):
        return times(inv(x),y)

    kernel = {x: 2**sum(int(i==j) for i,j in enumerate(x)) for x in group}
    powers = [{x:int(x==unit) for x in group}]
    for _ in range(7):
        previous = powers[-1]
        powers.append({x:sum(previous[y]*kernel[diff(y,x)] for y in group)
                       for x in group})
    count = failures = 0
    for h in range(2,8):
        for j in range(1,h):
            for x,y,r in product(group,repeat=3):
                middle = times(x,r)
                reflected = times(y,inv(r))
                wrong = times(inv(r),y)
                first = powers[j][r]*powers[h-j][diff(middle,y)]
                second = powers[h-j][diff(x,reflected)]*powers[j][diff(reflected,y)]
                bad = powers[h-j][diff(x,wrong)]*powers[j][diff(wrong,y)]
                assert first == second
                failures += int(first!=bad)
                count += 1
    assert failures > 0
    return count,failures


def scales():
    # Powers of H with kappa=H^16 and L0=H^4.
    assert 17-11*10 <= -5*16
    assert 2*4-16 <= -4             # Haar correction
    assert max(4-8, 12-16) == -4   # seam and spatial costs
    assert 1+4 == 5                 # largest time power
    assert 4*4 == 16


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("These checks require Python assertions.")
    scales()
    print("Seam shifts", spread())
    print("S3 bridge identities and wrong-side failures", bridge())
    for sides in ((2,3), (3,3), (2,2,2)):
        for r in (1,2,3):
            print("open", sides, r, rooted(sides, r))
            print("torus", sides, r, seam(sides, r))
            print("twisted", sides, r, twist(sides, r))
    print("compact square checks", compact_test())
