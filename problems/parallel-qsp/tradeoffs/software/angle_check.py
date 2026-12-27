"""Audit an angle-balancing proposal and its spacing bound, without floats.

This is additional evidence. The ordinary check of the response, norm
enclosures and compiled filters remains mandatory.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial
from confidence import pi_approximation, up_sqrt, UNIT
from check import insist, nat


@lru_cache(maxsize=4096)
def cosine(t):
    # t is an exact fraction of pi. The circle convention allows endpoints.
    if t in (0, 1):
        return 1-2*t, Q(0)
    x = pi_approximation()*t
    a = Q(1)
    for j in range(30, 0, -2):
        a = 1-a*x*x/(j*(j-1))
    # Error of pi, Taylor remainder (degree 31), final binary rounding.
    err = Q(2, 10**15)
    insist(Q(1, 10**15)+Q(16, 5)**32/factorial(32)+Q(1, UNIT) < err,
           "cosine error")
    return Q(round(UNIT*a), UNIT), err


def audit(points, k, groups, claim, cyclic=None):
    den = nat(claim["den"], 1)
    angles = [nat(n) for n in claim["angles"]]
    n = len(points)
    q = (n+k-1)//k
    insist(q > 0 and len(angles) == k*q and max(angles) <= den,
           "missing or invalid angle")
    # Replay in rank order. Padded objects represent constants.
    indices = sorted(range(k*q), key=lambda i: (angles[i], i))
    rows = [[] for _ in range(k)]
    sums = [0]*k
    span = 0
    for start in range(0, k*q, k):
        batch = indices[start:start+k]
        span = max(span, angles[batch[-1]]-angles[batch[0]])
        for j, i in zip(sorted(range(k), key=lambda j: (-sums[j], j)), batch):
            if i < n:
                rows[j].append(i)
            sums[j] += angles[i]
        insist(max(sums)-min(sums) <= span, "angle sums diverged")
    insist(sorted(sorted(row) for row in rows) == groups, "angle allocation differs")
    if cyclic is not None:
        stride = sorted(sorted(i for i in indices[r::k] if i < n) for r in range(k))
        insist(stride == cyclic, "angle stride differs")
    # The nearer conjugate of exp(i*pi*t) is the upper one. The product
    # of the two chord lengths is 2|w| |z-cos(pi*t)| by Joukowski.
    displacement = Q(k*q-n)
    for i, (x, y, r) in enumerate(points):
        a, err = cosine(Q(angles[i], den))
        displacement += min(2, up_sqrt(2*(abs(x-a)+abs(y)+r+err)))
    width = Q(span, den)*(pi_approximation()+Q(1, 10**15))
    log_bound = 2*k*up_sqrt(q*(2*width+4*displacement/k))
    return dict(angle_width=width, angle_displacement=displacement,
                angle_log_cost=log_bound)
