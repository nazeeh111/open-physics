"""Finite controls for winding-predictions.tex. Run with python3 -ISB.

The spin and anchor identities use rational arithmetic. The smoothed
cycle and the sign of an entry of a fractional power use floating point.
These tests check finite examples only. No continuum limit, Wilson decay
rate or physical spectrum follows from running them.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import ceil, comb, cos, exp, expm1, fsum, log, pi, sin, sqrt


def positive(matrix):
    """Check the exact pivots in symmetric elimination."""
    assert matrix == [list(row) for row in zip(*matrix)]
    while matrix:
        pivot = matrix[0][0]
        assert pivot > 0
        matrix = [[a - row[0]*b/pivot for a, b in zip(row[1:], matrix[0][1:])]
                  for row in matrix[1:]]


def spin_grams():
    """Compare local conditional updates with the Fourier integral."""
    checked = 0
    for t, k, first in product((Q(1, 4), Q(1, 3), Q(1, 2)), (4, 7, 8, 13, 16), (0, 1)):
        # t parametrizes the sampled spin transition, with d = -log(t).
        c = t/(1+t*t)
        for x, y in product((-1, 1), repeat=2):
            weights = [(1+t*x*z)*(1+t*z*y) for z in (-1, 1)]
            assert (weights[1]-weights[0])/sum(weights) == c*(x+y)

        def update(vector, parity):
            # Coordinates are coefficients of spins at the original times.
            out = {}
            for i, a in vector.items():
                if 2 <= i <= 2*k and i % 2 == parity:
                    for j in (i-1, i+1):
                        out[j] = out.get(j, 0) + c*a
                else:
                    out[i] = out.get(i, 0) + a
            return out

        m = (k-4)//2
        residuals = []
        v = update({k+1: Q(1)}, first)
        for _ in range(m+1):
            assert min(v) > 2 and max(v) < 2*k
            w = update(v, 1-first)
            residuals.append({i: v.get(i, 0)-w.get(i, 0) for i in v.keys() | w.keys()})
            v = update(w, first)

        def dot(f, g):
            return sum(a*b*t**abs(i-j) for i, a in f.items() for j, b in g.items())

        gram = [[dot(f, g) for g in residuals] for f in residuals]
        # Integral of lambda(theta)^n against the parity spin density.
        # lambda = c^2 (1+z)(1+z^-1), density coefficients = t^(2|j|).
        moments = [c**(2*n)*sum(comb(2*n, n+j)*t**(2*abs(j))
                                for j in range(-n, n+1)) for n in range(2*m+3)]
        shift = int((k+1) % 2 == first)
        indices = range(m+1)
        assert gram == [[moments[i+j+shift] - moments[i+j+shift+1]
                         for j in indices] for i in indices]
        # Compare every polynomial at once to the normalized uniform
        # integral on [c^2, 3c^2]. Use pi < 4 in the density lower bound.
        uniform = [c**(2*n)*Q(3**(n+1)-1, 2*(n+1)) for n in range(2*m+1)]
        scale = (1-4*c*c)*(1-t*t)/(1+t*t)*c**(2*shift)/4
        assert scale > 0
        positive(gram)
        positive([[gram[i][j] - scale*uniform[i+j] for j in indices] for i in indices])
        checked += 1
    return checked


def spin_prediction():
    """Condition the actual pair on four and then two spins."""
    checked = 0
    for t, k in product((Q(1, 3), Q(1, 2)), (4, 7, 8, 16)):
        # Sample times -1,1,2,k+1,2k,2k+1.
        def prediction_norm(anchors):
            masses, sums = {}, {}
            for path in product((-1, 1), repeat=6):
                p = Q(1, 2)
                for x, y, gap in zip(path, path[1:], (2, 1, k-1, k-1, 1)):
                    p *= (1+x*y*t**gap)/2
                key = tuple(path[i] for i in anchors)
                masses[key] = masses.get(key, 0) + p
                sums[key] = sums.get(key, 0) + p*path[0]*path[3]/4
            assert sum(masses.values()) == 1
            return sum(sums[key]**2/mass for key, mass in masses.items())

        delta = prediction_norm((1, 2, 4, 5)) - prediction_norm((1, 5))
        x, y = t**(2*k-2), t**(2*k)
        assert delta == t**4/8*(x/(1+x)-y/(1+y)) > 0
        checked += 1
    return checked


def poisson_weights(mean):
    """Truncate numerically and start at the mode to avoid underflow."""
    stop = ceil(mean + 24*sqrt(mean) + 100)
    assert stop*(1+log(mean/stop))-mean < -200  # Chernoff log tail bound
    weights = [1.0]*(stop+1)
    for j in range(int(mean), 0, -1):
        weights[j-1] = weights[j]*j/mean
    for j in range(int(mean), stop):
        weights[j+1] = weights[j]*mean/(j+1)
    total = fsum(weights)
    return [a/total for a in weights]


def winding_cycle():
    """Check all 256 modes and the pairing by two numerical methods."""
    ell, k, d = 128, 7, 1
    rho = exp(-log(ell)/sqrt(ell))
    size = 2*ell
    levels = [min(i, size-i) for i in range(size)]
    weights = [rho**j for j in levels]
    total = fsum(weights)
    stationary = [a/total for a in weights]
    rows, w = [], []
    for i, j in enumerate(levels):
        left, right = (i-1) % size, (i+1) % size
        # Uniformized jump probabilities at rate 2 ell.
        p, q = [0.5 if levels[x] < j else rho/2 for x in (left, right)]
        h = -rho**(ell-max(j, levels[left]))
        g = rho**(ell-max(j, levels[right]))
        assert abs(p*h+q*g) < 1e-14 * max(abs(h), g)
        rows.append((left, right, p, q, 1-p-q, h, g))
        w.append(2*ell*(p*h*h+q*g*g))
    mean = fsum(a*b for a, b in zip(stationary, w))
    centered = [x-mean for x in w]
    weighted = [sqrt(a)*b for a, b in zip(stationary, centered)]

    def modes():
        # Eigenvectors of the generator conjugated by sqrt(stationary).
        yield 0.0, [sqrt(a) for a in stationary]
        bias = (1-rho)/(2*sqrt(rho))
        for j in range(1, ell):
            theta = j*pi/ell
            energy = ell*(1+rho-2*sqrt(rho)*cos(theta))
            yield energy, [sin(theta*i) for i in range(size)]
            yield energy, [sin(theta)*cos(theta*x)-bias*sin(theta*x) for x in levels]
        yield 2*ell*(1+rho), [(-1)**x*rho**((ell-x)/2) for x in levels]

    amplitudes = []
    for energy, v in modes():
        norm = sqrt(fsum(x*x for x in v))
        for i, (left, right, p, q, _, _, _) in enumerate(rows):
            hv = ell*(2*(p+q)*v[i] - sqrt(rho)*(v[left]+v[right]))
            assert abs(hv-energy*v[i]) < 1e-9*norm
        if energy > 0:
            assert 1 < log(ell)**2/16 <= energy <= 4*ell
            a = fsum(x*y for x, y in zip(v, weighted))/norm
            amplitudes.append((energy, a*a))
    assert len(amplitudes) == size-1
    variance = fsum(x*x for x in weighted)
    assert abs(fsum(a for _, a in amplitudes)/variance - 1) < 1e-11
    spectral = fsum(a*exp(-log(ell)*e)*(-expm1(-k*d*e))/e
                    for e, a in amplitudes)/ell

    # Independently propagate the mark and the first two current moments.
    # At a jump of size h the new second moment uses v(y)+2h u(y)+h^2.
    f = centered
    smooth = [0.0]*size
    for mass in poisson_weights(2*ell*log(ell)):
        smooth = [a+mass*b for a, b in zip(smooth, f)]
        f = [s*f[i]+p*f[l]+q*f[r] for i, (l, r, p, q, s, _, _) in enumerate(rows)]
    u, v = [0.0]*size, [0.0]*size
    first, second = [0.0]*size, [0.0]*size
    for mass in poisson_weights(2*ell*k*d):
        first = [a+mass*b for a, b in zip(first, u)]
        second = [a+mass*b for a, b in zip(second, v)]
        v = [s*v[i] + p*(v[l]+2*h*u[l]+h*h) + q*(v[r]+2*g*u[r]+g*g)
             for i, (l, r, p, q, s, h, g) in enumerate(rows)]
        u = [s*u[i] + p*(u[l]+h) + q*(u[r]+g)
             for i, (l, r, p, q, s, h, g) in enumerate(rows)]
    assert max(map(abs, first)) < 1e-12
    assert abs(fsum(a*b for a, b in zip(stationary, second))/(k*d*mean)-1) < 1e-10
    # The time-reversed left half has the opposite sign. The two halves
    # together contribute 2(v-u^2), and the mark divides by 2 ell.
    direct = fsum(a*b*(v-u*u) for a, b, u, v in zip(stationary, smooth, first, second))/ell
    assert direct > 0 and spectral > 0 and abs(direct/spectral-1) < 1e-9
    return direct, spectral


def mul(*matrices):
    a = matrices[0]
    for b in matrices[1:]:
        columns = list(zip(*b))
        a = [[sum(x*y for x, y in zip(row, col)) for col in columns] for row in a]
    return a


def four_slices():
    """Test both edge derivatives and correlated spatial translates."""
    states = range(3)
    eigenvalues = (Q(1), Q(69, 100), Q(1, 10))
    vectors = ((1, 1, 1), (1, -1, 0), (1, 1, -2))

    @lru_cache(None)
    def power(n, mode=None):
        # A mode extracts the coefficient of log(lambda_mode) in dT^n/dn.
        modes = states if mode is None else [mode]
        terms = [(vectors[j], eigenvalues[j]**n/sum(x*x for x in vectors[j]))
                 for j in modes]
        return [[sum(a*v[i]*v[j] for v, a in terms) for j in states] for i in states]

    t = power(1)
    assert min(map(min, t)) == Q(1, 200)
    assert 1/3 - sqrt(eigenvalues[1])/2 + sqrt(eigenvalues[2])/6 < -0.02
    # Real and imaginary parts of the same mark in a three-step strip.
    marks = (((2, -8, 0), (1, 9, -3), (-1, -9, 1)),
             ((3, 1, 6), (-7, 0, 4), (6, 1, -2)))
    strips = [mul(t, [[t[i][j]*mark[i][j]/10 for j in states] for i in states], t)
              for mark in marks]
    b, k = 3, 5
    r = 2*k+b-2
    inner = power(r-2)
    right = [mul(power(k-2), m, power(r-k-b)) for m in strips]
    translates = ((0, 1, 2), (1, 0, 2))  # swap leaves the transition unchanged
    volume = len(translates)
    # Compute the first two conditional moments of the right predictions
    # by matrix multiplication, separately from the anchor enumeration.
    channels = range(len(strips))
    right_means = [mul(t, a, t) for a in right]
    mixed = {}
    for g, i, j in product(translates, channels, channels):
        joint = [[right[i][y][u]*right[j][g[y]][g[u]]/inner[y][u]
                  for u in states] for y in states]
        mixed[g, i, j] = mul(t, joint, t)
    for period in (16, 20, 24):
        z = sum(a**period for a in eigenvalues)
        outer = power(period-r)
        left = [mul(power(period-r-b-1), list(zip(*m)), t) for m in strips]

        def trace_pair(s, plus=None, minus=None):
            def component(m):
                a = mul(list(zip(*m)), power(s, plus), m, power(period-2*b-s, minus))
                return sum(a[i][i] for i in states)
            return sum(map(component, strips))/z

        # Compute the four-anchor predictions at given outer states x,v.
        # Use unnormalized spatial sums, dividing the final squares by volume.
        mass = pair = norm = 0
        covariances = [0]*volume
        scores = {j: [0, 0] for j in (1, 2)}
        for x, v in product(states, repeat=2):
            samples = []
            for y, u in product(states, repeat=2):
                prob = t[x][y]*inner[y][u]*t[u][v]*outer[v][x]/z
                values = [sum(a[g[v]][g[x]]*b_[g[y]][g[u]] for a, b_ in zip(left, right))
                          / (outer[v][x]*inner[y][u]) for g in translates]
                samples.append((y, u, prob, values))
            outer_mass = sum(p for _, _, p, _ in samples)
            bridge = power(r)[x][v]
            assert outer_mass == outer[v][x]*bridge/z
            means = [sum(p*a[i] for _, _, p, a in samples)/outer_mass for i in range(volume)]
            for pos, g in enumerate(translates):
                for i, j in product(channels, repeat=2):
                    cov = (mixed[g, i, j][x][v]/bridge
                           - right_means[i][x][v]*right_means[j][g[x]][g[v]]/bridge**2)
                    weight = left[i][v][x]*left[j][g[v]][g[x]]/outer[v][x]**2
                    covariances[pos] += outer_mass*weight*cov
            mass += outer_mass
            pair += outer_mass*sum(means)/volume
            for y, u, p, a in samples:
                delta = sum(a)-sum(means)
                norm += p*delta**2/volume
                for j in scores:
                    edge, middle = power(1, j), power(r-2, j)
                    common = middle[y][u]/inner[y][u]
                    scores[j][0] += p*delta*(edge[x][y]/t[x][y]-common)/volume
                    scores[j][1] += p*delta*(common-edge[u][v]/t[u][v])/volume
        assert mass == 1 and pair == trace_pair(k)
        assert norm == sum(covariances) > 0 and covariances[1] != 0
        for j, (incoming, outgoing) in scores.items():
            expected = trace_pair(k, plus=j) - trace_pair(k, minus=j)
            assert incoming and outgoing and incoming+outgoing == expected
        # The sign of the drop need not be positive at finite period.
        assert (trace_pair(k)-trace_pair(k+1) < 0) == (period == 16)
    return 3


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for the finite controls")
    print("Exact spin Gram matrices and integral lower bounds", spin_grams())
    print("Exact spin prediction differences", spin_prediction())
    direct, spectral = winding_cycle()
    print("Numerical 256-state current pairing by jumps and spectrum",
          f"{direct:.12g}", f"{spectral:.12g}")
    print("Exact four-slice score and covariance identities, periods checked", four_slices())
    print("Fractional power sign checked numerically")


if __name__ == "__main__":
    main()
