"""Exact simplex for few variables. All input numbers must be int or Fraction.

maximize(rows, objective) returns (x, y) for a maximum or (None, y) for
infeasibility. Unbounded is a ValueError carrying a feasible point and ray.
verify and verify_ray check the certificates directly in the input units.
"""

from fractions import Fraction
from math import gcd, lcm
from operator import mul


class Unbounded(ValueError):
    """A feasible point and improving direction for an unbounded objective."""

    def __init__(self, point, ray):
        super().__init__("unbounded objective")
        self.point = point
        self.ray = ray


def _primitive(values):
    """Return primitive integers and a positive multiplier num/den."""
    if all(type(x) is int for x in values):
        num = 1
        integers = values
    else:
        if not all(isinstance(x, (int, Fraction)) for x in values):
            raise TypeError("linear programs require int or Fraction coefficients")
        num = lcm(*(x.denominator for x in values))
        integers = tuple(x.numerator * (num // x.denominator) for x in values)
    den = gcd(*integers) or 1
    if den != 1:
        integers = tuple(x // den for x in integers)
    return integers, num, den


def _dot(a, x):
    return sum(map(mul, a, x))


class _Basis:
    """Store only the coordinates of (artificial variable, original variables).

    For nonbasic variables u, the coordinates are
        (point + sum(directions[j] * u[j])) / scale.
    Variable order is artificial first, original variables, then row slacks.
    """

    def __init__(self, rows, size):
        self.rows = rows
        self.size = size
        self.ids = list(range(size))
        self.scale = 1
        self.point = [0] * size
        self.directions = [[int(i == j) for i in range(size)] for j in range(size)]

    def pivot(self, j, leaving):
        # The leaving variable equals (h - sum(g[i] * u[i])) / scale.
        if leaving < self.size:
            h = self.point[leaving]
            g = [-d[leaving] for d in self.directions]
        else:
            a, b = self.rows[leaving - self.size]
            h = b * self.scale - _dot(a, self.point)
            g = [_dot(a, d) for d in self.directions]
        p = g[j]
        if not p:
            raise ArithmeticError("zero pivot")
        incoming = self.directions[j]
        divisor = self.scale if p > 0 else -self.scale
        # These divisions are exact by the determinant formula for a basis change.
        self.point = [(p * x + h * w) // divisor for x, w in zip(self.point, incoming)]
        for i, col in enumerate(self.directions):
            if i != j:
                c = g[i]
                self.directions[i] = [(p * x - c * w) // divisor for x, w in zip(col, incoming)]
        if p > 0:
            self.directions[j] = [-x for x in incoming]
        self.scale = abs(p)
        self.ids[j] = leaving

    def leaving(self, direction):
        # Scan in Bland order, keeping the first equal ratio. Nonbasic
        # variables have no negative slope, so they never restrict the step.
        best = None
        top, bottom = 0, 1
        for i, slope in enumerate(direction):
            if slope < 0:
                value = self.point[i]
                if value == 0:
                    return i
                if best is None or value * bottom < top * (-slope):
                    best, top, bottom = i, value, -slope
        for label, (a, b) in enumerate(self.rows, self.size):
            slope = _dot(a, direction)
            if slope > 0:
                value = b * self.scale - _dot(a, self.point)
                if value == 0:
                    return label
                if best is None or value * bottom < top * slope:
                    best, top, bottom = label, value, slope
        return best

    def optimize(self, cost):
        while True:
            entering = None
            for j, label in enumerate(self.ids):
                # Once nonbasic, the artificial variable remains fixed at zero.
                if label and (entering is None or label < self.ids[entering]):
                    if _dot(cost, self.directions[j]) > 0:
                        entering = j
            if entering is None:
                return
            direction = self.directions[entering]
            leaving = self.leaving(direction)
            if leaving is None:
                raise Unbounded(self.solution(), tuple(map(Fraction, direction[1:])))
            self.pivot(entering, leaving)

    def solution(self):
        return tuple(Fraction(x, self.scale) for x in self.point[1:])

    def dual(self, cost, multipliers, num=1, den=1):
        # Negative reduced profits of slacks give the scaled multipliers.
        y = [Fraction(0)] * len(self.rows)
        for label, direction in zip(self.ids, self.directions):
            if label >= self.size:
                i = label - self.size
                rn, rd = multipliers[i]
                y[i] = Fraction(-_dot(cost, direction) * rn * den, self.scale * rd * num)
        return tuple(y)


def maximize(rows, objective):
    """Maximize c*x with a*x <= b for each (a,b) in rows and with x >= 0.

    A finite optimum returns tuples of Fractions (x, y) satisfying
    y >= 0, y*A >= c, and y*b == c*x. For infeasibility return
    (None, y) with y >= 0, y*A >= 0, y*b < 0. An unbounded objective
    raises Unbounded, a subclass of ValueError.
    """
    c, cn, cd = _primitive(tuple(objective))
    size = len(c) + 1
    constraints = []
    multipliers = []
    first, minimum = None, 0
    for i, (a, b) in enumerate(rows):
        values = (*a, b)
        if len(values) != size:
            raise ValueError("row width differs from objective length")
        scaled, rn, rd = _primitive(values)
        rhs = scaled[-1]
        if rhs < minimum:
            first, minimum = i, rhs
        constraints.append(((-1, *scaled[:-1]), rhs))
        multipliers.append((rn, rd))

    basis = _Basis(constraints, size)
    if first is not None:
        # Maximize -z for A*x - z <= b. One pivot gives z = -min(b).
        phase_one = (-1,) + (0,) * len(c)
        basis.pivot(0, size + first)
        basis.optimize(phase_one)
        if basis.point[0]:
            return None, basis.dual(phase_one, multipliers)
        # z started positive and has the first label. It wins every tie
        # on the step that reaches zero, hence is already nonbasic.

    cost = (0, *c)
    basis.optimize(cost)
    return basis.solution(), basis.dual(cost, multipliers, cn, cd)


def _valid_data(rows, objective, *vectors):
    return (
        all(isinstance(vector, (list, tuple)) for vector in vectors)
        and all(len(a) == len(objective) for a, _ in rows)
        and all(isinstance(v, (int, Fraction)) for a, b in rows for v in (*a, b))
        and all(
            isinstance(v, (int, Fraction)) for vector in (objective, *vectors) for v in vector
        )
    )


def _inner(a, b):
    return sum(u * v for u, v in zip(a, b, strict=True) if u and v)


def verify(rows, objective, x, y):
    """Check a finite optimum or Farkas certificate in the original units."""
    rows, objective = tuple(rows), tuple(objective)
    if not _valid_data(rows, objective, () if x is None else x, y):
        return False
    if len(y) != len(rows) or any(v < 0 for v in y):
        return False
    selected = [(a, b, v) for (a, b), v in zip(rows, y) if v]
    value = sum(v * b for a, b, v in selected)
    for j, c in enumerate(objective):
        if sum(v * a[j] for a, b, v in selected) < (0 if x is None else c):
            return False
    if x is None:
        return value < 0
    return (
        len(x) == len(objective)
        and all(v >= 0 for v in x)
        and all(_inner(a, x) <= b for a, b in rows)
        and _inner(objective, x) == value
    )


def verify_ray(rows, objective, point, ray):
    """Check feasibility, recession inequalities and strict improvement."""
    rows, objective = tuple(rows), tuple(objective)
    return (
        _valid_data(rows, objective, point, ray)
        and len(point) == len(ray) == len(objective)
        and all(v >= 0 for v in (*point, *ray))
        and all(_inner(a, point) <= b and _inner(a, ray) <= 0 for a, b in rows)
        and _inner(objective, ray) > 0
    )
