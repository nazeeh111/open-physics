#!/usr/bin/env python3
"""Certify two Newtonian four-body solutions with flat inertia through order 19.

Uses only standard-library integer and rational arithmetic. Run with python3 -B.
See finite-jets.md for the contraction test and the trajectory enclosure.
"""

from fractions import Fraction
from itertools import combinations
import json
from math import isqrt
from pathlib import Path

SCALE = 10**90
RADIUS = SCALE // 10**60
PAIRS = tuple(combinations(range(4), 2))


def require(condition, message):
    if not condition:
        raise ValueError(message)


class Box:
    """Closed interval [lo, hi] / SCALE with integer endpoints."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    @classmethod
    def enclose(cls, value):
        q = Fraction(value) * SCALE
        return cls(q.numerator // q.denominator, -(-q.numerator // q.denominator))

    def widen(self, amount):
        return Box(self.lo - amount, self.hi + amount)

    def midpoint(self):
        return Fraction(self.lo + self.hi, 2 * SCALE)

    def magnitude(self):
        return max(abs(self.lo), abs(self.hi))

    def __add__(self, other):
        if isinstance(other, int):
            return Box(self.lo + other * SCALE, self.hi + other * SCALE)
        return Box(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if isinstance(other, int):
            a, b = self.lo * other, self.hi * other
            return Box(min(a, b), max(a, b))
        p = (self.lo * other.lo, self.lo * other.hi,
             self.hi * other.lo, self.hi * other.hi)
        return Box(min(p) // SCALE, -(-max(p) // SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, int):
            require(other > 0, "positive integer divisor needed")
            return Box(self.lo // other, -(-self.hi // other))
        return self * (1 / other)

    def __rtruediv__(self, other):
        require(self.lo > 0 or self.hi < 0, "possible zero denominator")
        return Box(SCALE**2 // self.hi, -(-SCALE**2 // self.lo)) * other

    def sqrt(self):
        require(self.lo > 0, "pair separation not certified")
        return Box(isqrt(SCALE * self.lo), isqrt(SCALE * self.hi) + 1)


class Dual:
    """A value and all its first derivatives with respect to initial parameters."""

    __slots__ = ("value", "grad")

    def __init__(self, value, grad):
        self.value, self.grad = value, grad

    def __add__(self, other):
        if isinstance(other, Dual):
            return Dual(self.value + other.value,
                        [a + b for a, b in zip(self.grad, other.grad)])
        return Dual(self.value + other, self.grad)

    __radd__ = __add__

    def __neg__(self):
        return Dual(-self.value, [-a for a in self.grad])

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if isinstance(other, Dual):
            return Dual(self.value * other.value,
                        [a * other.value + b * self.value
                         for a, b in zip(self.grad, other.grad)])
        return Dual(self.value * other, [a * other for a in self.grad])

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, Dual):
            q = self.value / other.value
            return Dual(q, [(a - q * b) / other.value
                            for a, b in zip(self.grad, other.grad)])
        return Dual(self.value / other, [a / other for a in self.grad])

    def __rtruediv__(self, other):
        q = other / self.value
        return Dual(q, [-q * a / self.value for a in self.grad])

    def sqrt(self):
        root = self.value.sqrt()
        return Dual(root, [a / (2 * root) for a in self.grad])


def variables(params):
    n = len(params)
    return [Dual(t, [t * 0 + int(i == j) for j in range(n)])
            for i, t in enumerate(params)]


def initial(params):
    a, b, c, p, q, x, y, z, w = params
    zero = a * 0
    one = zero + 1
    mass = [one, one, p, q]
    pos = [(zero, zero, one), (zero, zero, -one), (a, zero, zero), (b, c, zero)]
    vel = [(x, y, zero), (-x, -y, zero), (zero, zero, z), (zero, zero, w)]
    return mass, pos, vel


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def diff(x, y):
    return tuple(a - b for a, b in zip(x, y))


def centered_square(mass, vectors):
    """Inertia for positions or twice the kinetic energy for velocities."""
    total = 0
    for i, j in PAIRS:
        d = diff(vectors[i], vectors[j])
        total += mass[i] * mass[j] * dot(d, d)
    return total / sum(mass)


def expand(mass, pos, vel, degree, *, pairs=PAIRS):
    """Ordinary Taylor coefficients of positions to degree+2 and U to degree."""
    positions = [pos, vel]
    potential = []
    history = {pair: ([], [], []) for pair in pairs}
    for n in range(degree + 1):
        acc = [[0, 0, 0] for _ in mass]
        u = 0
        for i, j in pairs:
            # d is the difference vector, s its squared norm, b = s^(-3/2).
            d, s, b = history[i, j]
            d.append(diff(positions[n][i], positions[n][j]))
            coeff = 2 * sum(dot(d[k], d[n-k]) for k in range((n+1)//2))
            if n % 2 == 0:
                coeff += dot(d[n//2], d[n//2])
            s.append(coeff)
            products = [s[k] * b[n-k] for k in range(1, n+1)]
            if n == 0:
                inv_distance = 1 / s[0].sqrt()
            else:
                inv_distance = -sum(k * v for k, v in enumerate(products, 1)) / (2*n)
            # s b = 1 / sqrt(s). At n = 0 the lower-order sum is empty.
            b.append((inv_distance - sum(products)) / s[0])
            u += mass[i] * mass[j] * inv_distance
            for axis in range(3):
                force = sum(d[k][axis] * b[n-k] for k in range(n+1))
                acc[i][axis] -= mass[j] * force
                acc[j][axis] += mass[i] * force
        potential.append(u)
        positions.append([tuple(x / ((n+1)*(n+2)) for x in a) for a in acc])
    return positions, potential


def equations(params):
    mass, pos, vel = initial(params)
    _, u = expand(mass, pos, vel, 16)
    return [centered_square(mass, vel) - u[0], *u[2::2]]


def inverse(matrix):
    """Exact rational Gauss-Jordan elimination on a square matrix."""
    n = len(matrix)
    rows = [row + [Fraction(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for j in range(n):
        pivot = max(range(j, n), key=lambda i: abs(rows[i][j]))
        rows[pivot], rows[j] = rows[j], rows[pivot]
        divider = rows[j][j]
        require(divider != 0, "singular midpoint")
        rows[j] = [x / divider for x in rows[j]]
        for i in range(n):
            if i != j:
                factor = rows[i][j]
                rows[i] = [x - factor * y for x, y in zip(rows[i], rows[j])]
    return [row[n:] for row in rows]


def isolate(center, system=equations, radius=RADIUS):
    """Bound x -> x - C F(x) on the box around center, in the infinity norm."""
    require(all(x.lo == x.hi for x in center), "center must be on the decimal grid")
    domain = [x.widen(radius) for x in center]
    residual = system(center)
    jac = [v.grad for v in system(variables(domain))]
    require(len(center) == len(residual) == len(jac), "square system needed")
    midpoint = [[x.midpoint() for x in row] for row in jac]
    # C is the exact rational inverse, enclosed for the two products below.
    c = [[Box.enclose(x) for x in row] for row in inverse(midpoint)]
    shift = max(dot(row, residual).magnitude() for row in c)
    slope = max(sum((dot(row, col) - int(i == j)).magnitude()
                    for j, col in enumerate(zip(*jac))) for i, row in enumerate(c))
    if system is equations:
        require(shift * 10**70 < SCALE, "central correction too large")
        require(slope * 10**40 < SCALE, "contraction factor too large")
    require(shift * 32 < radius, "central correction exceeds 1/32 of radius")
    require(slope * 32 < SCALE, "contraction factor exceeds 1/32")
    require(shift * SCALE + slope * radius < radius * SCALE, "image not interior")
    return domain


def bracket(name, value, lo, hi):
    require(Fraction(lo) * SCALE < value.lo <= value.hi < Fraction(hi) * SCALE, name)
    print(f"  {lo} < {name} < {hi}")


def check_coefficients(params, bounds):
    mass, pos, vel = initial(params)
    require(all(m.lo > 0 for m in mass), "mass sign")
    a, _, c, *_ = params
    require((2*a*c).lo > 0, "tetrahedron determinant")
    require(dot(diff(pos[0], pos[2]), diff(vel[0], vel[2])).hi < 0,
            "pair 13 should be approaching")
    series, u = expand(mass, pos, vel, 18)
    # Independently extract the coefficient of t^20 from the squared distances.
    total = 0
    for i, j in PAIRS:
        d = [diff(q[i], q[j]) for q in series]
        total += mass[i] * mass[j] * sum(dot(d[k], d[20-k]) for k in range(21))
    coeff = total / sum(mass)
    virial = 2*u[18] / 380
    require(max(coeff.lo, virial.lo) <= min(coeff.hi, virial.hi), "virial mismatch")
    bracket("[t^20] I", coeff, *bounds)


def add(x, y):
    return [tuple(a + b for a, b in zip(p, q)) for p, q in zip(x, y)]


def times(x, factor):
    return [tuple(a * factor for a in p) for p in x]


def advance(mass, pos, vel, h, degree):
    """Taylor step with an interval remainder on a verified a priori enclosure."""
    span = Box(0, h.hi)
    radius = (h*h).hi
    tube = [[x.widen(radius) for x in p] for p in add(pos, times(vel, span))]
    acc = times(expand(mass, tube, vel, 0)[0][2], 2)
    require(all(x.magnitude() < 2*SCALE for a in acc for x in a), "tube too small")
    for i, j in PAIRS:
        d = diff(tube[i], tube[j])
        require(dot(d, d).lo > SCALE, "pair distance at most 1 possible")
    speeds = add(vel, times(acc, span))
    data = expand(mass, pos, vel, degree-2)[0]
    remainder = expand(mass, tube, speeds, degree-1)[0]
    p = remainder[degree]
    v = times(remainder[degree+1], degree+1)
    for k in reversed(range(degree)):
        p = add(data[k], times(p, h))
        v = add(times(data[k+1], k+1), times(v, h))
    return p, v


def check_trajectory(params):
    mass, pos, vel = initial(params)
    start = centered_square(mass, pos)
    for i in range(1, 13):
        pos, vel = advance(mass, pos, vel, Box.enclose("1/6"), 19)
        if i == 6:
            bracket("I(1)-I(0)", centered_square(mass, pos) - start, "1e-15", "3e-15")
    bracket("I(2)-I(0)", centered_square(mass, pos) - start, "1.12207e-9", "1.12211e-9")
    print("  All six pair distances exceed 1 on [0,2].")


def main():
    roots = json.loads(Path(__file__).with_name("roots.json").read_text())
    for key, bounds in (("increasing", ("2.09700975e-15", "2.09700977e-15")),
                        ("decreasing", ("-6.5575787e-12", "-6.5575786e-12"))):
        print(key, flush=True)
        params = isolate([Box.enclose(s) for s in roots[key]])
        check_coefficients(params, bounds)
        if key == "increasing":
            check_trajectory(params)
    print("Both solutions have zero inertia derivatives of orders 1 through 19.")


if __name__ == "__main__":
    main()
