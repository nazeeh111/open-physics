"""Positive transfer and projector controls for the asymmetric seam."""
from fractions import Fraction as Q
from itertools import product
from math import exp, log, sqrt


def cut(a, b, n, v):
    u, w = (1-a*a)/(1+a*a), 2*a/(1+a*a)
    ground, orthogonal = (u, w), (w, -u)

    def k(j, r, x):
        return ground[r]*ground[x]+b**j*orthogonal[r]*orthogonal[x]

    sites = (0, 1)
    norm = 1+b**n
    p = [[k(v, r, x)*k(n-v, x, r)/norm for x in sites] for r in sites]
    assert sum(map(sum, p)) == 1
    m = [sum(row) for row in p]
    h2 = 0
    strict = 0
    for r, s in product(sites, repeat=2):
        upper = sum(k(v, r, x)*k(n-v, s, x) for x in sites)
        assert upper == k(n, r, s)
        entry = sum(sqrt(float(p[r][x]*p[s][x])) for x in sites)
        assert entry <= float(upper/norm)+1e-14
        if entry+1e-12 < float(upper/norm):
            strict += 1
        h2 += entry**2
    assert (strict == 0) == (2*v == n)
    information = sum(float(p[r][x])*log(float(p[r][x]/(m[r]*m[x])))
                      for r, x in product(sites, repeat=2))
    response = -log(h2)
    assert response+1e-13 >= log(float(norm*norm/(1+b**(2*n))))
    assert response <= 2*information+1e-13
    return strict


def endpoint(beta, t, y):
    # p(Y) proportional to e^(±Y), and Y=sqrt(a_t) Z.
    p = 1/(1+exp(-2*y))
    u = (sqrt(p), sqrt(1-p))
    du = ((1-p)*sqrt(p), -p*sqrt(1-p))
    ang = sum((u[i]*du[j]+du[i]*u[j])**2 for i, j in product(range(2), repeat=2))
    J = beta/(t*(1-t))*(p*(2*(1-p))**2+(1-p)*(2*p)**2)
    assert abs(ang-t*(1-t)*J/(2*beta)) < 1e-13
    assert abs(ang-t*(1-t)*J/beta) > 1e-6


if __name__ == "__main__":
    cases = strict = 0
    for a, b, n in product((Q(1, 4), Q(1, 2), Q(2, 3)), (Q(1, 3), Q(3, 4)), range(4, 11)):
        for v in range(1, n):
            strict += cut(a, b, n, v)
            cases += 1
    checks = 0
    for args in product((.5, 1., 3., 10.), (.05, .3, .5, .7, .95), (-3., -.4, 0., .6, 2.)):
        endpoint(*args)
        checks += 1
    print(cases, "cuts,", strict, "strict asymmetric entries,", checks, "angular Fisher checks")
