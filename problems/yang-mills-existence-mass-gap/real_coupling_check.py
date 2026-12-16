#!/usr/bin/env python3
"""Finite checks for the real-coupling entropy estimate.

Use python3 real_coupling_check.py with no third-party dependencies.
The two-level examples are transfer matrices, not gauge simulations.
The integer period ordering is checked exactly. Trace, finite-difference
and quadrature comparisons are floating-point discriminating checks.
"""
from bisect import bisect_left
from math import exp, fsum, hypot, log, sqrt
from random import Random


def check(cond, name):
    if not cond:
        raise ArithmeticError(name)


def schedules():
    cases = 0
    for t in range(24, 24*65, 24):
        m = t//8
        shifts = range(t//2, 3*t//4, 2)
        check(len(shifts) == m, "offset count")
        for z in shifts:
            r = z + 2*(m-1)
            check(t//2 <= z <= r <= t-4, "period range")
            check(6*z >= 2*t+1 and 2*r <= 2*t-1, "boundary orders")
            check((2*t+1)*(r-2) <= (2*t-1)*r, "adjacent orders")
            cases += 1
    return cases


def renyi(p, u):
    if u == 1:
        return -fsum(x*log(x) for x in p)
    return log(fsum(x**u for x in p))/(1-u)


def normalized(p):
    z = fsum(p)
    return [x/z for x in p]


def distance2(p, q):
    return fsum((sqrt(x)-sqrt(y))**2 for x, y in zip(p, q))


def holder_test():
    rng = Random(87384)
    cases = 0
    for n in [2, 5, 17, 77]:
        for eps in [1/48, 1/96, 1/1024]:
            for _ in range(100):
                p, q = [normalized([exp(8*rng.random()) for _ in range(n)])
                        for j in range(2)]
                alpha, gamma = 1/(1+eps), 1/(1-eps)
                diff = renyi(q, gamma)-renyi(p, alpha)
                check(eps*diff <= -2*log(1-distance2(p,q)/2)+1e-13,
                      "conjugate-order inequality")
                cases += 1
    return cases


def matrix(model, b):
    # Symmetric T_b = exp(-bV/2) T_0 exp(-bV/2), V = diag(1,0).
    a, x, d = model
    return a*exp(-b), x*exp(-b/2), d


def matpower(t, r):
    # Direct multiplication, independent of eigenvalue evaluation.
    a, x, d = t
    if r == 0:
        return 1., 0., 1.
    if r == 1:
        return t
    if r % 2:
        l, m, n = matpower(t, r-1)
        return l*a+m*x, l*x+m*d, m*x+n*d
    l, m, n = matpower(t, r//2)
    return l*l+m*m, m*(l+n), m*m+n*n


def probability(model, b, r):
    a, x, d = matrix(model, b)
    delta = hypot(a-d, 2*x)
    return normalized([1., ((a+d-delta)/(a+d+delta))**r])


def cov(t, r, lag):
    a, _, d = matpower(t, r)
    z = a+d
    return matpower(t, lag)[0]*matpower(t, r-lag)[0]/z-(a/z)**2


def means(model, b, r):
    a, _, d = matpower(matrix(model, b), r)
    return a/(a+d)


def response(model, t, endpoint):
    h = 1e-6
    cases = 0
    for j in range(1, 24):
        b = endpoint*(j/24)
        for r in range(t//2, t+1, 2):
            mat = matrix(model, b)
            values = [cov(mat,r,l) for l in range(r)]
            lower = values[r//2]
            check(lower >= -1e-12 and min(values) >= lower-1e-12,
                  "antipodal covariance minimum")
            deriv = (means(model,b-h,r)-means(model,b+h,r))/(2*h)
            check(abs(deriv-fsum(values)) < 1e-7, "susceptibility")
            speed = distance2(probability(model,b+h,r),
                              probability(model,b-h,r))/(2*h)**2
            check(4*speed <= r*r*lower+2e-6, "Fisher derivative")
            cases += 1
    return cases


def length_grid(model, t, endpoint, steps):
    def density(b):
        v = matrix(model,b)
        a, x, d = v
        l, m, n = matpower(v, t//4)
        values=[]
        for r in range(t//2, t+1, 2):
            z = l*l + 2*m*m + n*n
            values.append(r*max(0.,l*l/z-((l*l+m*m)/z)**2))
            l, m, n = l*a+m*x, l*x+m*d, m*x+n*d
        return sqrt(fsum(values))
    dx = endpoint/steps
    grid = [0.]
    prev = density(0.)
    for j in range(1, steps+1):
        val = density(j*dx)
        grid.append(grid[-1]+0.5*dx*(prev+val))
        prev = val
    return grid


def path(model, t, endpoint):
    steps, m = 512, t//8
    grid = length_grid(model,t,endpoint,steps)
    total = grid[-1]
    coarse = length_grid(model,t,endpoint,steps//2)[-1]
    check(abs(total-coarse) < 1e-6, "quadrature convergence")
    check(64*total**2 <= t, "test case lies outside hypothesis")

    def cut(i):
        if i == 0:
            return 0.
        if i == m:
            return endpoint
        w = i*total/m
        j = bisect_left(grid,w)
        return endpoint*(j-1+(w-grid[j-1])/(grid[j]-grid[j-1]))/steps

    cuts = list(map(cut, range(m+1)))
    initial = renyi(probability(model,0.,t/3),1)
    final = renyi(probability(model,endpoint,t),1)
    eps = 1/(2*t)
    alpha, gamma = 1/(1+eps), 1/(1-eps)
    paths = []
    for z in range(t//2, 3*t//4, 2):
        ds, upper = 0., initial
        for i in range(m):
            r = z+2*i
            p, q = [probability(model,b,r) for b in cuts[i:i+2]]
            ds += distance2(p,q)
            check(renyi(p,alpha) <= upper+1e-11, "entropy nesting")
            upper = renyi(q,gamma)
        check(final <= upper+1e-11, "endpoint nesting")
        paths.append(ds)
    check(fsum(paths)/m <= 16*total**2/t+1e-8, "offset averaging")
    check(final <= initial+4*t*min(paths)+1e-9, "telescoping")
    check(final <= initial+64*total**2+1e-9, "entropy conclusion")
    return final-initial


if __name__ == "__main__":
    print("exact integer schedules", schedules())
    print("conjugate Renyi orders", holder_test())
    responses, changes = 0, []
    for model in [(1., 0., exp(-.01)), (1.,.003,.97),
                  (.99,.009,.976), (1.,.08,.95)]:
        for t in [24, 48, 96]:
            for endpoint in [.008, .0102]:
                responses += response(model,t,endpoint)
                changes.append(path(model,t,endpoint))
    check(min(changes)<0<max(changes), "both signs of entropy change")
    print("two-level responses", responses)
    print("coupling paths", len(changes), "including exact label crossings")
    print("all finite checks passed")
