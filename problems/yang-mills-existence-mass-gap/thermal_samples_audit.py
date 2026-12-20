#!/usr/bin/env python3
"""Independent finite controls for the review in samples-review.md.

Only Python's standard library is used. All trace and interpolation
identities are checked over rational numbers. Floating point checks
are separately identified. No Wilson expectation is estimated.
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations
from math import (
    acosh, atan, ceil, cos, cosh, e, exp, log, log1p, pi, prod, sin, sqrt
)


def budgets():
    """Check the central modulus and both tail constants without large arrays."""
    c = Q(1, 8192)
    for T, H, delta in (
        (Q(1), Q(1, 4), Q(1, 8)),
        (Q(20), Q(1, 512), Q(15, 16)),
        (Q(1, 16), Q(3), Q(1, 1024)),
    ):
        radius = 32 * (1 + T + H + delta)
        multiples = Q(0)
        g = delta
        while g <= radius / 2:
            D = g / 4
            count = ceil(4 / c)
            multiples += c * count / D
            assert 2 * c * count * D >= 2 * g
            g *= 2
        count = ceil(8 * H / (c * delta))
        assert 2 * c * count * delta / 4 >= 4 * H
        multiples += 4 * c * count / delta
        assert multiples <= 33 * (1 + H / delta) / delta
        eta_squared = delta**2 / (1024 * (1 + H / delta))
        assert 4 * eta_squared <= (delta / 8)**2
        assert delta / 64 + Q(32, 3) * multiples * eta_squared < delta
        assert radius / 2 >= max(16 * H, 16 * T)
    # A deliberately enlarged rational envelope, using e < 3,
    # log(6) < 2, log(2) < 3/4 and 1/e < 1/2.
    bound = 2 * (2 * 3 * 2 + 4 * 3 * Q(3, 4) + 4 * (Q(1, 2) + Q(1, 16)))
    assert bound < 50 and 50 * c <= Q(1, 128)
    assert min(Q(1, 4), Q(7, 32)) - 50 * c > Q(1, 8)
    print("Central modulus and two signed tails passed, rational excess factor", bound)


def endpoint_and_alias():
    """Show exactly where endpoint equality could be lost and test alias signs."""
    L = 6
    z = Q(2)
    positive_endpoint = z**(-2 * L)
    for n in (2, 5, 10, 40):
        # Probabilities at log(2) and -n log(2).
        w = (1 - positive_endpoint) / (z**(2 * L * n) - positive_endpoint)
        assert (1 - w) * positive_endpoint + w * z**(2 * L * n) == 1
        assert w * z**((2 * L - 1) * n) <= z**(-n)
    assert positive_endpoint < 1 and w < z**(-400)
    # Signed momentum indices on a circle of length P. The positive
    # Fourier sign must recover k=2 and its aliases.
    q = 11
    data = {(1, 2): Q(3), (1, 2 - q): Q(1, q*q), (3, -2): Q(2), (4, 0): Q(1)}
    data.update({(-x, -k): w * z**(-2 * L * x) for (x, k), w in data.items()})
    mass = sum(data.values())

    def reading(s, j):
        return sum(float(w * z**(-s * x)) * complex(cos(2*pi*k*j/q), -sin(2*pi*k*j/q))
                   for (x, k), w in data.items()) / float(mass)

    for s in (0, 1, L, L + 2, 2 * L):
        projected = sum(reading(s, j) * complex(cos(4*pi*j/q), sin(4*pi*j/q))
                        for j in range(q)) / q
        direct = sum(w * z**(-s * x) for (x, k), w in data.items()
                     if (k - 2) % q == 0) / mass
        assert abs(projected - float(direct)) < 2e-14
        assert abs(reading(s, 0) - reading(2*L - s, 0)) < 2e-14
    assert (Q(3) + Q(1, q*q)) / mass != Q(2) / mass
    print("Weak-limit endpoint loss exposed, orientation and Fourier aliases passed")


def interpolation():
    """Test complex continuation on nodes whose binary64 values coincide."""
    N = 7
    t = Q(1, 2**70)
    q = 1 - t
    # zeta = 2N + i * 2 atan(t)/log(q). Write q**zeta in Q(i).
    omega = 2 * atan(float(t)) / log1p(-float(t))
    assert abs(complex(2*N, omega)) < 3*N
    root_re = q**(2 * N) * (1 - t*t) / (1 + t*t)
    root_im = q**(2 * N) * 2*t / (1 + t*t)
    nodes = [q**j for j in range(N)]
    assert len(set(nodes)) == N and len(set(map(float, nodes))) == 1
    re = [Q(0)] * N
    im = [Q(0)] * N
    ar, ai = Q(1), Q(0)
    values = []
    # Direct cardinal polynomials are intentionally ill-conditioned.
    for r in nodes:
        values.append((ar, ai))
        poly = [Q(1)]
        for s in nodes:
            if s != r:
                poly = [(a - s*b) / (r - s)
                        for a, b in zip([0] + poly, poly + [0])]
        assert max(map(abs, poly)) > 2**390
        re = [a + ar*b for a, b in zip(re, poly)]
        im = [a + ai*b for a, b in zip(im, poly)]
        ar, ai = ar*root_re - ai*root_im, ai*root_re + ar*root_im
    assert sum(map(abs, re + im)) < 2**(8*N)
    b = [(-1)**j * (3*j + 1) for j in range(N)]
    samples = [sum(c*r**k for r, c in zip(nodes, b)) for k in range(N)]
    for component, poly in enumerate((re, im)):
        exact = sum(c*pair[component] for c, pair in zip(b, values))
        assert exact == sum(x*y for x, y in zip(samples, poly))
    print("Complex interpolation passed exactly on", N, "distinct nodes rounding to 1.0")


def norming_grid():
    """Stress the a priori grid on two branches and a very short interval."""
    P, K, N = 80, 1.5, 8
    for a, b in ((0, K), (K, 4), (K + 0.1, K + 0.10001)):
        mid, half = (a+b)/2, (b-a)/2
        # A cubic in cosh x is a combination of the allowed frequencies
        # L-j, 0 <= j <= 3. It vanishes at all three coarse samples.
        def value(x):
            z = cosh(x)
            return abs((z-cosh(a))*(z-cosh(mid))*(z-cosh(b))) * exp(-P*max(0, x-a)/2 if a >= K else 0)

        assert max(map(value, (a, mid, b))) == 0
        A = 8*N + 1.5*P*(b-a)
        count = ceil(pi * e * A)
        sampled = max(value(mid+half*cos(pi*j/count)) for j in range(count+1))
        tested = max(value(a+(b-a)*j/4000) for j in range(4001))
        assert 0 < tested <= 2*sampled
    # Exact activation condition of the second hole at the two vertical sides.
    ratio = 65
    v = acosh(ratio - 1)
    on_side = 2 / sqrt(ratio) * cos(pi/4) * cosh(v/2)
    assert abs(on_side - 1) < 1e-14
    print("Angular grid covered both weight branches, coarse mesh failed, second hole activated")


def right_extrapolation():
    """Check the stronger sublinear obstruction using exact cosh determinants."""
    # T = 256 u, delta = 3 u, K = 263 u with u = log(2)/8.
    # A period of 72 and t0=2 give L=32. Include the lag-zero constraint.
    unit = log(2) / 8
    assert 3*unit < min(1, 256*unit/64)
    momentum = 2*pi/72 * round(263*unit/(2*pi/72))
    assert 262*unit < momentum
    nodes = [259, 260, 261, 262]
    target = 256
    rates = (0, 1, 2, 4)

    def entry(t, j):
        return Q(2)**(t*j) + Q(2)**(-t*j)

    def determinant(columns):
        total = Q(0)
        for perm in permutations(range(len(columns))):
            inversions = sum(x > y for i, x in enumerate(perm) for y in perm[i+1:])
            total += (-1)**inversions * prod(entry(t, columns[j]) for t, j in zip(rates, perm))
        return total

    den = determinant(nodes)
    assert den > 0
    weights = []
    for i, j in enumerate(nodes):
        columns = nodes.copy()
        columns[i] = target
        a = determinant(columns) / den
        cardinal = prod(Q(target**2-k**2, j**2-k**2) for k in nodes if k != j)
        assert 0 < a / cardinal <= 1
        weights.append(a)
    assert sum(map(abs, weights)) < 6**(len(nodes)-1)
    for t in rates:
        assert sum(a * entry(t, j) for j, a in zip(nodes, weights)) == entry(t, target)
    # Across the cone kink even a single midpoint row carries extra cost.
    assert exp(72 * (259-257) * unit / 2) > 1
    print("Exact right extrapolation passed at four rates including zero and the anchor")


def adaptive_traces():
    """Use a fixed baseline before learning which lags the procedure requests."""
    P, t0, n = 64, 1, 5
    L = P//2 - 2*t0
    d = n + 1
    T = d * log(2)
    delta = log(2) / 128
    unit = 2*pi / P
    k = ceil((T + 1) / unit)
    K = unit*k
    shift = (pi + 8*log(P)) / P
    # Increase the common shift by less than 4 log(2)/P to make
    # the heat trace and all readings rational. Use a log(2) anchor.
    D = 4 * ceil(P * (K/2 + shift) / (4 * log(2)))
    assert 0 <= D*log(2)/P - K/2 - shift < 4*log(2)/P
    assert 0 < delta < min(1, T/64)
    # Each energy is in units of log(2), each momentum in units of 2pi/P.
    levels = [(Q(0), 0), (Q(1), 0)]
    edges = [(0, 1, None)]
    for j in range(d+1):
        p = round(-(K-j*log(2))/(2*unit))
        for sign in (1, -1):
            i = len(levels)
            levels += [(Q(D, P)-Q(j, 2), sign*p), (Q(D, P)+Q(j, 2), sign*(p+k))]
            edges.append((i, i+1, j))
    assert all(E*log(2) >= abs(p)*unit for E, p in levels)
    assert sum(E == 0 for E, _ in levels) == 1

    def dyadic(x):
        assert x == int(x)
        return Q(2)**int(x)

    heat = sum(dyadic(-P*E/4) for E, _ in levels)
    assert 1 < heat < 2

    def trace(weights, s):
        out = defaultdict(Q)
        for i, j, index in edges:
            w = Q(1) if index is None else weights[index]
            assert 0 <= w <= 1
            for a, b in ((i, j), (j, i)):
                Ea, pa = levels[a]
                Eb, pb = levels[b]
                out[pb-pa] += w * dyadic(-P*Ea - (2*t0+s)*(Eb-Ea))
        assert out[k] == out[-k]
        return dict(out)

    def transcript(weights):
        z = sum(trace(weights, 0).values())
        pool = list(range(L-6, L+1))
        result = []
        idx = 2
        for _ in range(n):
            s = pool.pop(idx)
            answer = trace(weights, s)[k] / z
            result.append((s, answer))
            # Exact deterministic feedback, sensitive to the preceding answer.
            idx = 0 if not answer else 1 + answer.numerator % (len(pool) - 1)
        return result

    baseline = [Q(1, 2)] * d + [Q(0)]
    record = transcript(baseline)
    lags = [0] + [s for s, _ in record]
    assert lags[2:] != [s for s, _ in transcript([Q(0)]*(d+1))][1:]
    # Build a symmetric Laurent polynomial that vanishes on the transcript.
    # At s the variable is z = 2**(L-s). Each factor is z + 1/z - y_s.
    poly = {0: Q(1)}
    for s in lags:
        y = dyadic(L-s) + dyadic(s-L)
        new = defaultdict(Q)
        for j, a in poly.items():
            new[j+1] += a
            new[j-1] += a
            new[j] -= y*a
        poly = new
    assert poly[d] == 1 and all(poly[j] == poly[-j] for j in range(d+1))
    coeff = [poly[0]/2] + [poly[j] for j in range(1, d+1)]
    scale = Q(1, 2) / max(map(abs, coeff))
    changed = [w + scale*c for w, c in zip(baseline, coeff)]
    assert changed[d] == scale > 0 == baseline[d]
    assert transcript(changed) == record
    N = 2*(n+1)
    V = 1 + max(0, log(N/(P*delta)))
    simple = 2*P*delta + 5*N*log(2)
    strong = 64*(P*delta*(V+1)+N*exp(-V))
    assert simple < strong and scale >= dyadic(-5*N) / 4
    matches = {s for s in range(2*L+1) if trace(baseline, s) == trace(changed, s)}
    assert matches == set(lags) | {2*L-s for s in lags}
    assert trace(baseline, 1) != trace(changed, 1)
    print("Common levels", len(levels), "adaptive lags", lags[1:], "equal anchor and reversals, lag 1 differs")


def midpoint():
    """Separate a zero atom, slow near-zero leakage, and a true period rate."""
    for P in (32, 64, 128, 256, 512):
        L = P//2 - 2
        # Exact signed trace with unit zero atom and a log(2) transition.
        def unnormalized(s):
            return 1 + Q(2)**(-s) + Q(2)**(s-2*L)

        M = unnormalized(L)
        curvature = unnormalized(L-1) - M
        assert M > 1 and curvature == Q(2)**(-L-1)
        assert unnormalized(L+1) == unnormalized(L-1)
        # A pair at x = log(2)/P and -x, with the thermal reverse ratio.
        x, g = log(2)/P, log(2)/2
        reverse = exp(-2*L*x)
        diff = 2 * exp(-L*x) * (cosh(x) - 1) / (1+reverse)
        assert 0.1 < P**2 * diff < 1
        bump_rate = (2*g*g/(x*(g-x)) + log1p(reverse)) / P
        assert 1 < bump_rate < 1.2
    print("Midpoint curvature removed a zero atom, near-zero leakage separated it from the smooth bump")


if __name__ == "__main__":
    budgets()
    endpoint_and_alias()
    interpolation()
    norming_grid()
    right_extrapolation()
    adaptive_traces()
    midpoint()
