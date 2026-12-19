"""Independent controls for measured heat. Runs with python3 -ISB.

The Poisson calculations and jump identities use exact rational bounds.
The final cyclic probabilities and sharpness ratios are floating-point
diagnostics. No extrapolation is used to prove the limiting results.
"""
from fractions import Fraction as Q
from itertools import product
from math import cos, cosh, exp, fsum, log, pi, sinh, sqrt
from random import Random


def apply(s, u):
    return [sum(a*b for a, b in zip(row, u)) for row in s]


def pairing(u, v):
    return sum(a*b for a, b in zip(u, v))


def gen(s, u):
    return [x-y for x, y in zip(apply(s, u), u)]


def log_series(x):
    """Enclose log(x) for x in [1,2] by the atanh series."""
    assert 1 <= x <= 2
    r = (x-1)/(x+1)
    s, u = Q(0), r
    for j in range(13):
        s += 2*u/(2*j+1)
        u *= r*r
    return s, s + 2*u/(27*(1-r*r))


def upper_log(x):
    """Rational upper bound using dyadic reduction to [1,2]."""
    assert x > 0
    p = 0
    while x < 1:
        x *= 2
        p -= 1
    while x > 2:
        x /= 2
        p += 1
    lo, hi = log_series(Q(2))
    return log_series(x)[1] + p*(lo if p < 0 else hi)


def ceil_log_argument(z):
    # Round upward with enough relative precision to shorten denominators.
    assert z > 0
    k = 1 << max(44, 44+z.denominator.bit_length()-z.numerator.bit_length())
    return Q(-((-z*k)//1), k)


def measure_case(s, f, g, t):
    # Unit profiles are coordinate vectors. Work with F = exp(t)*m(t),
    # and bound F, F', F'' using positive future powers of S.
    assert pairing(f, f) == pairing(g, g) == 1
    assert all(0 <= min(row) and sum(row) <= 1 for row in s)
    assert all(s[i][j] == s[j][i] for i in range(len(f)) for j in range(len(f)))
    n = 40
    assert 0 < t <= 4
    w = f
    moments = []
    for _ in range(n+3):
        moments.append(pairing(w, g))
        w = apply(s, w)
    a = [Q(0)]*3
    term = Q(1)
    for j in range(n+1):
        for i in range(3):
            a[i] += term*moments[i+j]
        term *= t/(j+1)
    # When an iterate vanishes, the remaining Poisson tail is exactly zero.
    tail = term/(1-t/(n+2)) if any(w) else Q(0)
    if a[0] == 0:
        assert not any(moments[:len(f)])
        return None
    upper = [x+tail for x in a]
    m = upper_log(ceil_log_argument(upper[0])) - t
    slope = a[1]/upper[0] - 1
    second = a[2]/upper[0] - (upper[1]/a[0])**2
    assert t*t*second + t*slope >= m
    assert t*t*second >= 2*m
    upper_second = upper[2]/a[0] - (a[1]/upper[0])**2
    return upper_second < 0


def rational_heat():
    matrices = [
        [[0, 1], [1, 0]],
        [[0, 1, 0], [1, 0, 0], [0, 0, 0]],
        [[2, 1, 1], [1, 1, 0], [1, 0, 0]],
        [[0, 3, 0, 1], [3, 0, 2, 0], [0, 2, 0, 3], [1, 0, 3, 0]],
    ]
    total = nonconvex = dead = 0
    for matrix in matrices:
        size = len(matrix)
        bound = max(map(sum, matrix))
        s = [[Q(x, bound) for x in row] for row in matrix]
        for i, j, t in product(range(size), range(size), [Q(1, 16), Q(3, 4), Q(4)]):
            u = [Q(k == i) for k in range(size)]
            v = [Q(k == j) for k in range(size)]
            h = measure_case(s, u, v, t)
            total += 1
            dead += h is None
            nonconvex += h is True
    assert dead and nonconvex
    return total-dead, dead, nonconvex


def jump_cases():
    """Differentiate the three moments directly on positive rational data."""
    rng = Random(193040)
    total = 0
    for size in (2, 3, 5, 8):
        for _ in range(24):
            rates = [[rng.randrange(7) for _ in range(size)] for _ in range(size)]
            s = [[Q(rates[i][j]+rates[j][i], 13*size)
                  for i in range(size)] for j in range(size)]
            f = [Q(rng.randint(1, 16), rng.randint(1, 17)) for _ in s]
            g = [Q(rng.randint(1, 16), rng.randint(1, 17)) for _ in s]
            r, z, a = gen(s, f), gen(s, gen(s, f)), gen(s, g)
            p = [b/c for b, c in zip(r, f)]
            moment = sum(y*x*w*w for x, y, w in zip(f, g, p)) - pairing(z, g)
            derivative = sum(-x*d*w*w+2*y*w*h-y*b*w*w
                             for x, y, w, d, h, b in zip(f, g, p, a, z, r))
            edges = dissipation = 0
            for i in range(size):
                for j in range(i):
                    q, b, d = g[i]*f[j], g[j]*f[i], p[i]-p[j]
                    edges += s[i][j]*(q-b)*d
                    dissipation += s[i][j]*(q+b)*d*d
            assert edges == moment
            assert derivative == -dissipation
            assert pairing(z, g) == pairing(r, a)
            total += 1
    return total


def cycle_cases():
    """Enumerate every event of a three-edge, two-state path."""
    checked = independent = 0
    for x, y, z in ((0.1, 0.8, 2.0), (1.0, 1.0, 1.0), (0.9, 0.1, 1.2)):
        for a in (0.04, 1.8):
            b = min(x, y)/2
            Z = 1+exp(-3*a-x-y-z)
            budget = log((1+exp(-2*a))/Z)
            def law(v):
                rows = []
                for i, j, k in product((-1, 1), repeat=3):
                    A, B = i*j*exp(-a-x-v), j*k*exp(-a-y+v)
                    prob = (1+A)*(1+B)*(1+i*k*exp(-a-z))/(8*Z)
                    score = -A/(1+A) + B/(1+B)
                    rows.append((prob, score))
                return rows
            rows = law(0)
            assert abs(fsum(p for p, s in rows)-1) < 1.e-14
            assert abs(fsum(p*s for p, s in rows)) < 1.e-14
            h = 1.e-5
            for (p,s), (q,_), (r,_) in zip(rows, law(h), law(-h)):
                assert abs(p*s-(q-r)/(2*h)) < 1.e-9
            for code in range(1, 256):
                bits = [(code >> i) & 1 for i in range(8)]
                sample = [row for row, bit in zip(rows, bits) if bit]
                prob = fsum(p for p, _ in sample)
                w = max(0., -log(prob))
                moment = fsum(p*s for p, s in sample)
                assert abs(moment) <= 4*prob*(sqrt(budget*w)+w)/b+1.e-12
                if all(bits[i] == bits[i ^ 2] for i in range(8)):
                    assert abs(moment) < 1.e-14
                    assert fsum(p*s*s for p, s in sample) <= prob*(budget+w)/b**2+1.e-13
                    independent += 1
                checked += 1
    return checked, independent


def walk_ratio(distance, alpha, nodes=4096):
    # Complex tilt in the integer-line integral, evaluated with a real
    # cosine and sine pair. The generator here is independent of the
    # two-state event enumeration.
    from math import sin
    t = distance/sinh(alpha)
    x, y = cosh(alpha), sinh(alpha)
    mass, first, second = [], [], []
    for i in range(nodes):
        a = 2*pi*(i-nodes//2)/nodes
        p = x*(cos(a)-1.)
        q = y*sin(a)
        phase = distance*(sin(a)-a)
        weight = exp(t*p)
        r, s = weight*cos(phase), weight*sin(phase)
        mass.append(r)
        first.append(r*p-s*q)
        second.append(r*(p*p-q*q)-2*s*p*q)
    z = fsum(mass)
    curvature = fsum(second)/z-(fsum(first)/z)**2
    return t*t*curvature/(log(z/nodes)+t*(x-1.)-distance*alpha)


def main():
    active, dead, nonconvex = rational_heat()
    print("Rational enclosures of the strong inequality:", active)
    print("Disconnected measurements:", dead)
    print("Strictly negative log curvatures:", nonconvex)
    print("Exact two-flow identities:", jump_cases())
    tested, independent = cycle_cases()
    print("Three-edge events and omitted-site subset:", tested, independent)
    ratios = [walk_ratio(10000, z) for z in (1.0, 0.5, 0.25, 0.125)]
    assert all(0 < a < b < 2 for a, b in zip(ratios, ratios[1:]))
    assert ratios[-1] > 1.9
    print("Tilted Fourier quadrature, numerical:", [round(x, 6) for x in ratios])


if __name__ == "__main__":
    main()
