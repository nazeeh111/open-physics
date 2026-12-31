#!/usr/bin/env python3
"""Exact finite checks of identities in the dominant-primary argument.

These examples test signs and coefficients. They do not verify the analytic
continuation, curve selection, asymptotic bounds or rigidity theorem.
"""

from fractions import Fraction as Q
from math import factorial
import unittest


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def shift(a, b):
    return tuple(x - y for x, y in zip(a, b))


def scaled(c, a):
    return tuple(c * x for x in a)


def deriv(series):
    return [n * x for n, x in enumerate(series) if n]


def product(a, b, operation):
    return [sum(operation(a[j], b[n-j]) for j in range(n+1))
            for n in range(min(len(a), len(b)))]


def harmonic(n, speed, radius, axis):
    """Taylor coefficient at zero of a circular orbit in the (0, axis) plane."""
    p = [Q(0)] * 3
    p[axis if n % 2 else 0] = (-1)**(n//2) * radius * speed**n / factorial(n)
    return tuple(p)


def inverse_power(s, power, first):
    """Solve s y' = power s' y using the supplied exact constant y(0)."""
    y = [Q(first)]
    for n in range(1, len(s)):
        y.append(sum(((power + 1)*k - n) * s[k] * y[n-k]
                     for k in range(1, n+1)) / (n*s[0]))
    return y


def pair_term(pos, offset, cube):
    """6 v dot V + 2 y dot V', expanded via V = offset * cube."""
    velocity = [scaled(i, d) for i, d in enumerate(pos) if i]
    offset_rate = [scaled(i, d) for i, d in enumerate(offset) if i]
    a = product(product(velocity, offset, dot), cube, Q.__mul__)
    b = product(product(pos, offset_rate, dot), cube, Q.__mul__)
    c = product(product(pos, offset, dot), deriv(cube), Q.__mul__)
    return [6*x + 2*y + 2*z for x, y, z in zip(a, b, c)]


class Limits(unittest.TestCase):
    def test_pair_identity(self):
        # Orthogonal orbital planes. Initial radii 1 and 4 give distance 3.
        n1, n2 = Q(1), Q(1, 8)
        q1 = [harmonic(k, n1, 1, 1) for k in range(17)]
        q2 = [harmonic(k, n2, 4, 2) for k in range(17)]
        d = [shift(b, a) for a, b in zip(q1, q2)]
        s = product(d, d, dot)
        inv = inverse_power(s, Q(-1, 2), Q(1, 3))
        cube = inverse_power(s, Q(-3, 2), Q(1, 27))
        a = pair_term(q1, d, cube)
        b = pair_term(q2, [scaled(-1, v) for v in d], cube)
        total = [x+y for x, y in zip(a, b)]
        self.assertEqual(total, [2*x for x in deriv(inv)])
        vel = [scaled(k, shift(scaled(n2**2, q1[k]), scaled(n1**2, q2[k])))
               for k in range(1, len(d))]
        last = product(product(vel, d, dot), cube, Q.__mul__)
        lhs = [v + n2**2*x + n1**2*y for v, x, y in zip(deriv(deriv(total)), a, b)]
        c = (n1**2 - n2**2) * (4**2 - 1)
        rhs = [2*w - c*x - (n1**2 + n2**2)*y + 4*z
               for w, x, y, z in zip(deriv(deriv(deriv(inv))), deriv(cube),
                                     deriv(inv), last)]
        self.assertEqual(lhs, rhs)
        self.assertEqual(len(lhs), 14)
        self.assertNotEqual(rhs[1], 0)

    def test_radial_and_angular_equations(self):
        # The primary and three light bodies form a 3 by 4 rectangle.
        pos = [(Q(3), Q(0)), (Q(0), Q(4)), (Q(3), Q(4))]
        vel = [(Q(-1, 8), Q(2, 3)), (Q(-3, 7), Q(1, 9)), (Q(-2, 3), Q(3, 5))]
        masses = [Q(1), Q(2, 3), Q(5, 4)]
        distances = [[0, 5, 4], [5, 0, 3], [4, 3, 0]]
        radii = [3, 4, 5]
        eps, sigma = Q(1, 128), Q(7, 9)

        def field(q, v, r):
            self.assertEqual(dot(q, q), r*r)
            return scaled(Q(1, r**3), q), shift(
                scaled(Q(1, r**3), v), scaled(3*dot(q, v)/r**5, q))

        def cross(u, v):
            return u[0]*v[1] - u[1]*v[0]

        central = [field(q, v, r) for q, v, r in zip(pos, vel, radii)]
        for i, (q, v, r) in enumerate(zip(pos, vel, radii)):
            f, df = (Q(0), Q(0)), (Q(0), Q(0))
            for j, m in enumerate(masses):
                f = shift(f, scaled(m, central[j][0]))
                df = shift(df, scaled(m, central[j][1]))
                if j != i:
                    u, du = field(shift(q, pos[j]), shift(v, vel[j]), distances[i][j])
                    f, df = shift(f, scaled(m, u)), shift(df, scaled(m, du))
            acc = shift(scaled(eps, f), central[i][0])
            jerk = shift(scaled(eps, df), central[i][1])
            s3 = 6*dot(v, acc) + 2*dot(q, jerk)
            self.assertEqual(s3 + 2*dot(q, v)/r**3,
                             eps*(6*dot(v, f) + 2*dot(q, df)))
            dr = dot(q, v)/r
            ddr = (dot(v, v) + dot(q, acc) - dr**2)/r
            d3r = (s3/2 - 3*dr*ddr)/r
            n = cross(q, v)/r**2
            dn = cross(q, acc)/r**2 - 2*n*dr/r
            c = (dn + 2*n*dr/r)/sigma
            dfr = (dot(v, f) + dot(q, df) - dr*dot(q, f)/r)/r
            self.assertEqual(c, eps*cross(q, f)/(sigma*r**2))
            self.assertEqual(d3r/sigma + (3*n**2 - Q(2, r**3))*dr/sigma,
                             2*r*n*c + eps*dfr/sigma)

    def test_tilt_identity(self):
        # Bilinear coordinates u = x + i y, v = x - i y give u*v + z*z.
        # Rational u values also test the polynomial identity after continuation.
        for a, b in [(Q(1), Q(-1)), (Q(2, 5), Q(7, 3))]:
            for h, k in [(Q(1), Q(2)), (2*a, 2*b), (Q(-2), Q(3, 2))]:
                for t in map(Q, range(5)):
                    v1, v2 = (1 - h*h*t*t)/a, (1 - k*k*t*t)/b
                    squared = (a-b)*(v1-v2) + (h-k)**2*t*t
                    self.assertEqual(squared, (a-b)*(1/a-1/b) + a*b*(h/a-k/b)**2*t*t)

    def test_chord_hessian(self):
        for d in [Q(1, 5), Q(1), Q(3, 2), Q(2)]:
            cosine = 1 - d*d/2
            direct = cosine*(1 - 1/d**3) + 3*(1 - cosine**2)/d**5
            self.assertEqual(direct, cosine + 2/d**3 - 1/(4*d))


if __name__ == "__main__":
    unittest.main()
