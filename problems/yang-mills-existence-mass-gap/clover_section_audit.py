"""Independent finite tests for the clover comparison. Run with python3 -ISB.

The SO(3), coefficient and transfer tests use exact rational arithmetic.
The SU(2) angular quadrature has an explicit finite-grid error bound.
The stage and transfer examples test calculations on models. They do
not simulate the funded run or establish spectral support in the limit.
"""

from fractions import Fraction as Q
from itertools import product
from math import cos, pi, sin, sqrt


def transpose(a):
    return tuple(zip(*a))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def multiply(a, b):
    return tuple(tuple(dot(row, col) for col in transpose(b)) for row in a)


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def linear(*terms):
    return tuple(tuple(sum(c * m[i][j] for c, m in terms)
                       for j in range(len(terms[0][1][0])))
                 for i in range(len(terms[0][1])))


def identity(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def so3():
    """Use independent SO(3) rotations for the six-face rank calculation."""
    eye = identity(3)
    x = ((0, 0, 0), (0, 0, -1), (0, 1, 0))
    y = ((0, 0, 1), (0, 0, 0), (-1, 0, 0))
    z = linear((1, multiply(x, y)), (-1, multiply(y, x)))

    def turn(g, c, s):
        m = linear((1, eye), (s, g), (1 - c, multiply(g, g)))
        assert multiply(m, transpose(m)) == eye
        return m

    def skew(m):
        return linear((Q(1, 8), m), (-Q(1, 8), transpose(m)))

    def pair(v, w):
        return Q(trace(multiply(transpose(v), w)), 3)

    sa, sb = Q(12, 13), Q(4, 5)
    a, b = turn(x, Q(5, 13), sa), turn(y, Q(3, 5), sb)
    # In a linear radial potential a signed loop gives the rotation or its inverse.
    clover = linear((2, skew(a)), (-2, skew(transpose(a))))
    assert clover == linear((sa, x))
    assert pair(clover, clover) == Q(2, 3) * sa**2
    # Spokes are identity. Three private outer links carry a, b and b.
    derivatives = []
    for v in (x, y, z):
        va, vb = multiply(v, a), multiply(v, b)
        dy = pair(skew(linear((1, va), (-1, v))), skew(b))
        derivatives.append((trace(va) / 3, (trace(va) + trace(vb)) / 3, dy))
    (r, d, _), (s, e, _), (t, f, g) = derivatives
    assert s == t == f == 0 and g == sa * sb / 48
    det = r * e * g
    assert det == sa**2 * sb**2 / 108
    print(f"SO(3) clover norm and tangent determinant {det} passed.")


def circles():
    """Exercise the SU(2) bit on conditional circles of a six-face Wilson link."""
    # Holonomies A, B, B as above, now unit quaternions around i and j.
    ca, sa, cb, sb = Q(5, 13), Q(12, 13), Q(3, 5), Q(4, 5)
    r = (ca, -sa, 0, 0)
    d = (4 + ca + cb, -sa, -sb, 0)
    b = (0, 0, (ca - 1) * sb / 16, sa * sb / 16)
    # Without conditioning on D the Haar sign on Y = 0 has nonzero tilt derivative.
    assert dot(r, b) == 0 and dot(r, r) == 1 and -dot(r, d) / 2 == -Q(18, 13)
    basis = []
    for v in (d, b, r, (1, 0, 0, 0)):
        for q in basis:
            c = dot(v, q)
            v = tuple(i - c * j for i, j in zip(v, q))
        n = sqrt(dot(v, v))
        assert n > 1e-6
        basis.append(tuple(t / n for t in v))
    e, f, g, j = basis
    d, b, r = [tuple(map(float, v)) for v in (d, b, r)]
    size = 2048
    errors = []
    for i, k in product(range(-2, 3), repeat=2):
        w = tuple((i * u + k * v) / 3 for u, v in zip(e, f))
        radius = sqrt(1 - dot(w, w))
        action, value = dot(d, w), dot(b, w)
        positive = 0
        for l in range(size):
            a = 2 * pi * (l + 0.231) / size
            m, n = radius * cos(a), radius * sin(a)
            u = tuple(p + m * s + n * t for p, s, t in zip(w, g, j))
            assert abs(dot(d, u) - action) < 1e-12
            assert abs(dot(b, u) - value) < 1e-12
            rank_coord = (dot(r, u) - dot(r, w)) / (radius * dot(r, g))
            positive += rank_coord <= sin(pi * value / 4)
        errors.append(abs(2 * positive / size - 1 - value / 2))
    assert max(errors) <= 2 / size + 1e-12
    print(f"{len(errors)} SU(2) circles passed with max sign error {max(errors):.8g}.")
    print("Conditioning on Y alone gives tilt derivative -18/13 at Y = 0.")


def stages():
    """Stress both signs of the sharp step discrepancy at a model Bank floor."""
    count = 0
    for k, add, surplus in product((1, 2, 13, 491), (0, 1, 9), (0, 7)):
        upper = k + add
        c = 64 * upper**2 + surplus
        puffs = 100000 * upper**6 * (1 + c)**2 + 1
        block = puffs**8
        assert block % 2 and block >= 3
        err = Q(1 + c, puffs**3)
        eps = Q(1, 10**15)
        assert k * err <= eps
        for leading, sign in product((Q(1, k), k, -k, -Q(1, k)), (-1, 1)):
            ratio = abs(leading + sign * err)
            assert (1 - eps) / k <= ratio <= (1 + eps) * k
            assert 1 / ratio <= c and ratio <= 3 * c
            count += 1
        # Even a tiny unremoved unit component defeats a grade-four upper estimate.
        assert Q(block**4, block) > 3 * c * (1 + Q(1, block))
    print(f"{count} model two-sided stage estimates passed with a unit leakage control.")


def transfer():
    """Compare a trace in position coordinates with the proposed joint spectral sum."""
    n = 4
    shift = tuple(tuple(int((i + 1) % n == j) for j in range(n)) for i in range(n))
    t = linear((2, identity(n)), (1, shift), (1, transpose(shift)))
    # A real insertion odd under strip reversal, with matrix elements in the null space.
    y = ((0, 2, -1, 3), (-2, 0, -4, 1), (1, 4, 0, 5), (-3, -1, -5, 0))
    assert transpose(y) == linear((-1, y))
    eig = (4, 2, 0, 2)
    width, start, period, rho = 4, 18, 96, 2
    earlier = 2 * start
    later = period - 2 * width - earlier
    assert 8 * rho < start + width // 2 and 4 * rho < min(earlier, later)
    powers = [identity(n)]
    for _ in range(period):
        powers.append(multiply(t, powers[-1]))
    assert trace(powers[period]) == sum(a**period for a in eig)
    phases = ((1, 0), (0, 1), (-1, 0), (0, -1))
    weights = {}
    for i, j in product(range(n), repeat=2):
        if not eig[i] * eig[j]:
            continue
        v = [sum(y[a][b] * phases[(b*j - a*i) % n][q]
                 for a, b in product(range(n), repeat=2)) for q in (0, 1)]
        weights[i, j] = Q(dot(v, v), n**2)
    assert all(any(w and (eig[i] - eig[j]) * sign > 0 for (i, j), w in weights.items())
               for sign in (-1, 1))
    cases = {}
    shifted = y
    for x in range(n):
        for s in range(-4 * rho, 4 * rho + 1):
            direct = trace(multiply(multiply(transpose(y), powers[earlier + s]),
                                    multiply(shifted, powers[later - s])))
            result = [sum(w * eig[i]**earlier * eig[j]**later * Q(eig[i], eig[j])**s
                          * phases[(x * (i - j)) % n][q] for (i, j), w in weights.items())
                      for q in (0, 1)]
            assert result == [direct, 0]
            cases[x, s] = direct
        shifted = multiply(multiply(shift, shifted), transpose(shift))
    assert cases[0, 1] != cases[0, -1]
    print(f"{len(cases)} direct periodic traces matched signed energies and spatial characters.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to keep assertions enabled.")
    so3()
    circles()
    stages()
    transfer()
