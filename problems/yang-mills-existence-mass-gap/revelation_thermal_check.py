"""Checks for the slice-information estimates in finite models.

All transfer and endpoint tests use exact rational arithmetic. The entropy
and finite Fourier tests are numerical controls, not asymptotic evidence.
"""
from fractions import Fraction as Q
from itertools import product
from math import cos, exp, fsum, log, pi, sin, sqrt


def check_transfer(r, t, n, width):
    u, v = (1-r*r)/(1+r*r), 2*r/(1+r*r)
    assert min(u, v) > 0 and u*u+v*v == 1
    x, y = (u, v), (v, -u)

    def k(m, i, j):
        return x[i]*x[j]+t**m*y[i]*y[j]

    z = 1+t**n
    m, d = n//2-width-1, 2*width+1
    assert 2*m+d+1 == n
    marginal = [k(n, i, i)/z for i in range(2)]
    p = {(i, j): k(n//2, i, j)**2/z for i, j in product(range(2), repeat=2)}
    assert sum(p.values()) == 1
    pair = fsum(float(a)*log(float(a/(marginal[i]*marginal[j])))
                for (i, j), a in p.items())
    assert log(float(z))-1e-14 <= pair <= 2*log(float(1+t**(n//2)))-log(float(z))+1e-14
    p = {}
    too_short = 0
    for i, j, l in product(range(2), repeat=3):
        p[i, j, l] = k(d, i, j)*k(m, j, l)*k(m+1, l, i)/z

        def bound2(a):
            return k(d, i, j)**2*k(a, i, i)*k(a, j, j)*k(a, l, l)**2/z**2

        assert p[i, j, l]**2 <= bound2(m)
        too_short += p[i, j, l]**2 > bound2(m+1)
    assert sum(p.values()) == 1
    slab = fsum(float(a)*log(float(a/((p[i, j, 0]+p[i, j, 1])*marginal[l])))
                for (i, j, l), a in p.items())
    assert pair-1e-14 <= slab <= 2*log(float(1+t**m))-log(float(z))+1e-14
    assert too_short >= 2
    return too_short


def check_fourier(beta, a, b):
    angles = [2*pi*i/257 for i in range(257)]

    def mean(v):
        return fsum(v)/len(angles)

    def law(angle):
        vals = [exp(beta*cos(x-angle)) for x in angles]
        d = mean(vals)
        return [v/d for v in vals]

    def proj(f, include_sines):
        q = [mean(f)]*len(angles)
        for k in range(1, 31):
            for trig in ((cos, sin) if include_sines else (cos,)):
                basis = [trig(k*x) for x in angles]
                c = 2*mean(v*w for v, w in zip(f, basis))
                q = [v+c*w for v, w in zip(q, basis)]
        return q

    def half(f, g):
        return [(v+w)/2 for v, w in zip(f, g)]

    def gap(f, g, e):
        def ent(q):
            return mean((v+2*e)*log(v+2*e) for v in q)
        return (ent(f)+ent(g))/2-ent(half(f, g))

    f, g = law(a), law(b)
    pf, pg = [proj(w, True) for w in (f, g)]
    err = 1e-10
    assert max(abs(v-w) for v, w in zip(f+g, pf+pg)) < err
    assert gap(pf, pg, err) > 0
    assert abs(gap(pf, pg, err)-gap(f, g, 0)) < 1e-8
    return max(abs(v-w) for v, w in zip(f, proj(f, False))) > .01


def check_root(beta, separation):
    strength = 36*(1+beta)**2
    points = [(cos(pi*j/512), sin(pi*j/512)) for j in range(-512, 512)]

    def posterior(sign):
        weights = [exp(strength*(x-1)+beta*sign*separation*y) for x, y in points]
        s = fsum(weights)
        return [p/s for p in weights]

    p, q = posterior(1), posterior(-1)
    delta = fsum(abs(v-w) for v, w in zip(p, q))
    sym = fsum((v-w)*2*separation*beta*y for v, w, (_, y) in zip(p, q, points))
    moment = fsum((v+w)*(2*separation*beta*y)**2 for v, w, (_, y) in zip(p, q, points))
    assert 0 < sym <= sqrt(delta*moment)
    assert moment < 24


if __name__ == "__main__":
    transfers = failures = 0
    for r, t, n, width in product((Q(1, 4), Q(1, 2), Q(3, 4)),
                                  (Q(3, 4), Q(9, 10), Q(19, 20)), (40, 56, 72), (2, 3)):
        failures += check_transfer(r, t, n, width)
        transfers += 1
    cases, missing = 0, 0
    for args in product((.1, .5, 1., 2.), (.4, 1.2), (-.4, -1.1)):
        missing += check_fourier(*args)
        cases += 1
    assert missing == cases
    samples = 0
    for beta, sep in product((1, 2, 4, 8, 16), (.01, .1, 1., 3., 6.)):
        check_root(beta, sep)
        samples += 1
    print(transfers, "transfer tests,", failures, "failed overlong connector bounds,",
          cases, "moment tests,", missing, "omitted sine failures,", samples, "root checks")
