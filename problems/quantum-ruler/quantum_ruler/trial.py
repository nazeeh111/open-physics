"""Proof of a variational upper bound using a finite quantum channel.

All arrays in the checker are matrices over Python integers. Numpy is a
convenient object-array container, not the source of any spectral guarantee.
"""
from fractions import Fraction as Q
import json
import numpy as np


def eye(d):
    return np.eye(d, dtype=object)


I2 = eye(2)
Z2 = np.array([[1, 0], [0, -1]], dtype=object)
UP = np.array([[0, 1], [0, 0]], dtype=object)
RUNG4 = np.kron(Z2, Z2)+2*(np.kron(UP, UP.T)+np.kron(UP.T, UP))
BONDS4 = [
    (build(a), build(b), w)
    for build in (lambda t: np.kron(I2, t), lambda t: np.kron(t, I2))
    for a, b, w in ((Z2, Z2, 1), (UP, UP.T, 2), (UP.T, UP, 2))
]


def gersh(m):
    """Maximum diagonal plus absolute off-diagonal row sum."""
    if not np.array_equal(m, m.T):
        raise ValueError("expected a real symmetric matrix")
    return max(sum(map(abs, row)) + row[i] - abs(row[i]) for i, row in enumerate(m))


class Emitter:
    """An isometric emission with a small reset branch to make it exact."""
    def __init__(self, raw, scale):
        self.a = np.array(raw, dtype=object)
        if self.a.ndim != 3 or self.a.shape[0] != 4 or self.a.shape[1] != self.a.shape[2]:
            raise ValueError("invalid tensor shape")
        if not all(type(x) is int for x in self.a.flat):
            raise ValueError("integer tensor required")
        d = self.d = self.a.shape[1]
        self.denom = scale**2*d
        self.slack = scale**2*eye(d)-sum(t@t.T for t in self.a)
        if gersh(-self.slack) > 0:
            raise ValueError("emission exceeds unit probability")
        if not np.array_equal(self.apply(eye(d)), self.denom*eye(d)):
            raise ArithmeticError("map must be unital")

    def apply(self, x, op=None):
        """Insertion multiplied by denom, including the reset contribution."""
        if op is None:
            op = eye(4)
        t = self.a
        return (self.d*sum(op[i, j]*(t[i]@x@t[j].T)
                           for i, j in zip(*np.nonzero(op))) +
                op[0, 0]*self.slack*np.trace(x))


def observables(a, b):
    """Return numerators for the leg and rung energies per spin."""
    d, u = a.d, a.denom
    if d != b.d or u != b.denom:
        raise ValueError("inconsistent cell")
    def link(left, right):
        return sum(w*left.apply(right.apply(eye(d), r), l) for l, r, w in BONDS4)
    leg = u*link(a, b)+a.apply(link(b, a))
    rung = u**2*a.apply(eye(d), RUNG4)+u*a.apply(b.apply(eye(d), RUNG4))
    return [leg, rung], 16*u**3


def check_trial(path):
    certificate = json.loads(path.read_text())
    scale, pot = certificate['scale'], certificate['potential_scale']
    if any(type(x) is not int or x <= 0 for x in (scale, pot)):
        raise ValueError("bad scale")
    a, b = (Emitter(t, scale) for t in certificate['emitters'])
    obs, den = observables(a, b)
    potentials = certificate['potentials']
    if len(potentials) != 2:
        raise ValueError("one potential required per observable")
    results = []
    for g, p in zip(obs, potentials):
        y = np.array(p, dtype=object)
        if y.shape != g.shape or not all(type(x) is int for x in y.flat):
            raise ValueError("invalid potential")
        if not np.array_equal(y, y.T):
            raise ValueError("nonsymmetric potential")
        res = g*pot + 16*a.denom*a.apply(b.apply(y))-den*y
        results.append(Q(gersh(res), den*pot))
    return tuple(results)
