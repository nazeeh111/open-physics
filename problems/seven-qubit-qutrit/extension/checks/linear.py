"""Integer row identities for homogeneous linear forms in commuting real moments."""
from math import gcd
from fractions import Fraction


def require(statement, message):
    if not statement:
        raise ValueError(message)


def put(out, row, scale=1):
    if scale:
        for i, n in row.items():
            value = out.get(i, 0) + scale * n
            if value:
                out[i] = value
            else:
                out.pop(i, None)
    return out


def combine(*pieces):
    out = {}
    for scale, row in pieces:
        put(out, row, scale)
    return out


class Basis:
    """Elimination includes a record of the coefficients on the tagged rows only."""

    def __init__(self, copy=None):
        self.pivots = {} if copy is None else dict(copy.pivots)

    def reduce(self, form, index=None, store=False):
        row = dict(form)
        record = {} if index is None else {index: 1}
        while row:
            p = max(row)
            if p not in self.pivots:
                if store:
                    self.pivots[p] = row, record
                break
            other, tags = self.pivots[p]
            a, b = other[p], -row[p]
            d = gcd(a, b)
            a, b = a//d, b//d
            row = combine((a, row), (b, other))
            record = combine((a, record), (b, tags))
            d = gcd(*row.values(), *record.values())
            if d > 1:
                row = {j: n//d for j, n in row.items()}
                record = {j: n//d for j, n in record.items()}
        return row, record

    def insert(self, form, index=None):
        self.reduce(form, index, True)


def certificate(eq, unit, tests, goal=None):
    """Return c from sum positive multiples of tests = goal - c * unit.

    When goal is absent we derive a contradiction with unit = 1.
    """
    aug = Basis(eq)
    if goal is not None:
        aug.insert(unit, -1)
    for i, row in enumerate(tests, 1):
        aug.insert(row, i)
    target = unit if goal is None else goal
    residual, z = aug.reduce(target, 0)
    require(not residual and z.get(0, 0), "target outside the certified span")
    if goal is None:
        c = Fraction(1)
        sign = 1
    else:
        c = Fraction(-z.get(-1, 0), z[0])
        sign = -1
    require(c > 0, "constant has wrong sign")
    require(all(z[0]*z.get(i, 0)*sign > 0 for i in range(1, len(tests)+1)),
            "nonpositive test coefficient")
    # Reconstruct from scratch, then check membership in the equality space.
    total = combine((z[0], target), (z.get(-1, 0), unit))
    for i, row in enumerate(tests, 1):
        put(total, row, z[i])
    require(not eq.reduce(total)[0], "nonzero residual")
    return c, z
