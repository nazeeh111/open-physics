"""Finite checks for local preparations and the nuclear norm.

The correlated register tests and response constants use exact rational
arithmetic. Transcendental entropy checks below are numeric controls only.
"""
from fractions import Fraction as Q
from itertools import product
from math import sqrt, sin, cos, log, exp, prod


def entropy(ps):
    return -sum(float(p)*log(float(p)) for p in ps if p)


def correlated(k, p, t):
    # Each input sign acts by exp(i theta X) with tan(theta/2) = t.
    # The pre-existing classical bit is shared by all sites.
    sine = 2*t/(1+t*t)
    cosine = (1-t*t)/(1+t*t)
    assert sine*sine + cosine*cosine == 1
    bias = 2*sine*cosine
    outputs = list(product((-1, +1), repeat=k))

    def conditioned(o, sign):
        return prod((1+sign*y*bias)/2 for y in o)

    # All signs positive. Flipping an input permutes its output sign.
    dist = {y:(1-p)*conditioned(y, +1)+p*conditioned(y, -1) for y in outputs}
    assert sum(dist.values()) == 1
    m = (1+(1-2*p)*bias)/2
    assert sum(q for y,q in dist.items() if y[0] == 1) == m
    # Distinct outputs at fixed choices need not factor.
    assert sum(q for y,q in dist.items() if y[0] == y[1] == 1) > m*m
    mi1 = log(2)-entropy([m, 1-m])
    mi = k*log(2)-entropy(dist.values())
    assert mi >= k*mi1-1e-11
    # Averaging all input signs kills every off-diagonal element.
    s2, c2 = sine*sine, cosine*cosine
    rho = {(y): (1-p)*s2**y.count(1)*c2**y.count(-1)
                 + p*c2**y.count(1)*s2**y.count(-1) for y in outputs}
    assert sum(rho.values()) == 1
    assert sum(q*y.count(1) for y,q in rho.items()) == k*(p+(1-2*p)*s2)
    assert entropy(rho.values()) >= entropy([p, 1-p])+mi-1e-11


def powers():
    n = 0
    for c,i,j in product((1, 2, 9, 31), range(1, 41), range(1, 13)):
        a = Q(c*i, 20)
        lam2 = a/(4*c)
        t2 = lam2*Q(j, 12)
        assert Q(8,3)*c*t2 <= Q(2,3)*a
        info = Q(2,9)*a*a*lam2/c**2
        energy = Q(2,3)*a*lam2
        assert info == a**3/(18*c**3)
        assert energy == a**2/(6*c)
        assert info - a/(6*c**2)*energy == a**3/(36*c**3)
        assert info/2 - a/(12*c**2)*energy == a**3/(72*c**3)
        n += 1
    return n


def nuclear():
    # Pure ground state, H = diag(0,s), s=1, localized X generator.
    c, a, beta = 1, 2, 1/6
    t = sqrt(a/(4*c))
    p = sin(t)**2
    log_trace = log(cos(t)+exp(-beta)*sin(t))
    assert log_trace >= entropy([p, 1-p])/2-beta*p >= a**3/(72*c**3)


def failure():
    # H projects onto |11>. Commuting flips with no crossed derivative
    # commutation have an interaction energy missed by the isolated costs.
    def energy(choices):
        return int(choices == (1, 1))
    assert energy((1, 1)) > energy((0, 1)) + energy((1, 0))


if __name__ == "__main__":
    count = 0
    for k, p, t in product(range(2, 7), (Q(1,8), Q(1,3), Q(2,5)),
                            (Q(1,9), Q(1,4), Q(2,5))):
        correlated(k, p, t)
        count += 1
    print(count, "correlated registers,", powers(), "response checks")
    nuclear()
    failure()
    print("Nuclear norm example and crossed-commutation control passed")
