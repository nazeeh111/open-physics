"""Exact controls of the SU(2) Wilson transverse derivative, independent of Fourier symbols.

Integer quaternion components avoid floating-point approximations. Edges are lifted
to signed plaquette words before taking the mixed Taylor coefficient. The expected
operator on transverse arrays is computed separately by shifted link differences.
"""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

ZERO = (0, 0, 0)
AXES = range(3)


def dot(a, b):
    return sum(u * v for u, v in zip(a, b))


def add(a, *rest):
    return tuple(x + sum(z[j] for z in rest) for j, x in enumerate(a))


def times(s, a):
    return tuple(s * x for x in a)


def cross(a, b):
    return tuple(a[j-2] * b[j-1] - a[j-1] * b[j-2] for j in AXES)


def random_color(rng):
    return tuple(rng.randint(-3, 3) for _ in AXES)


def quaternions(n, repetitions, seed):
    rng = Random(seed)
    sites = list(product(range(n), repeat=3))
    edges = list(product(sites, AXES))

    def shift(x, i, step=1):
        return tuple((q + step*(i == j)) % n for j, q in enumerate(x))

    words = [((1, x, i), (1, shift(x, i), j), (-1, shift(x, j), i), (-1, x, j))
             for x in sites for i, j in combinations(AXES, 2)]

    def radial(z, field):
        # Normalize Su(2) so each imaginary unit quaternion has length 1.
        # A product plaquette has zero first background derivative. The
        # imaginary coefficient of the mixed derivative is the ordered sum.
        # Terms quadratic within one exponential are purely real.
        leading = derivative = 0
        for loop in words:
            linear = mixed = back = ZERO
            for sign, x, j in loop:
                aa = times(sign, field[x, j])
                zz = times(sign, z[j])
                mixed = add(mixed, cross(back, aa), cross(linear, zz))
                linear = add(linear, aa)
                back = add(back, zz)
            assert back == ZERO
            leading += dot(linear, linear)
            derivative += 2 * dot(linear, mixed)
        return leading, derivative

    def stencil(z, field):
        # On the periodic grid the first derivative of 2I-S_i-S_i* is
        # [z_i, field(x-e_i)-field(x+e_i)] in direction i.
        leading = derivative = 0
        for x, j in edges:
            v = field[x, j]
            for i in AXES:
                m, p = field[shift(x, i, -1), j], field[shift(x, i), j]
                leading += dot(v, add(times(2, v), times(-1, m), times(-1, p)))
                derivative += 2 * dot(v, cross(z[i], add(m, times(-1, p))))
        return leading, derivative

    nonzero = gradient_failures = 0
    for _ in range(repetitions):
        z = [random_color(rng) for _ in AXES]
        field = dict.fromkeys(edges, ZERO)
        for word in words:
            color = random_color(rng)
            for s, x, j in word:
                field[x, j] = add(field[x, j], times(s, color))
        for x in sites:
            divergence = ZERO
            for j in AXES:
                divergence = add(divergence, field[x, j],
                                 times(-1, field[shift(x, j, -1), j]))
            assert divergence == ZERO
        for j in AXES:
            assert add(*[field[x, j] for x in sites]) == ZERO
        obs = radial(z, field)
        assert obs == stencil(z, field)
        nonzero += bool(obs[1])
        scalar = {x: random_color(rng) for x in sites}
        perturbed = {(x, j): add(v, scalar[x], times(-1, scalar[shift(x, j)]))
                     for (x, j), v in field.items()}
        aa = radial(z, perturbed)
        bb = stencil(z, perturbed)
        assert aa[0] == obs[0] < bb[0]
        gradient_failures += aa[1] != bb[1]
    assert nonzero and gradient_failures
    return repetitions*len(words), nonzero, gradient_failures


def velocities():
    # Rational spatial chord coordinates a_i=sin^2(k_i/2) give the full
    # speed deficit, including anisotropy and the forward-time correction.
    count = 0
    for abc in product((F(j, 10) for j in range(11)), repeat=3):
        m = sum(abc)
        if not m:
            continue
        velocity2 = sum(a*(1-a) for a in abc)/(m*(1+m))
        assert 1-velocity2 == (m*m + dot(abc, abc))/(m*(1+m))
        assert velocity2 <= 1/(1+m) < 1
        assert 3*velocity2 < 4*F(9,10)**2
        count += 1
    return count


if __name__ == "__main__":
    checks = [quaternions(n, 10, 31415*n) for n in (3, 4, 5)]
    words, signs, gradients = map(sum, zip(*checks))
    print("SU(2) elementary words", words, "tested transverse arrays", 30)
    print("wrong sign detected", signs, "longitudinal contamination detected", gradients)
    print("exact nonzero velocities", velocities())
