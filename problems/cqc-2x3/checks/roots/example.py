#!/usr/bin/env python3
"""Rational enclosures for the full-rank qubit--qutrit example, in nats."""
from fractions import Fraction as F
from math import isqrt


def check(condition, message):
    if not condition:
        raise ValueError(message)


def g(v):
    """Enclose g(sqrt(v)) by power sums and a geometric tail."""
    check(0 <= v < 1, "squared Bloch radius")
    n = 18
    lo = sum(v**j / (2*j*(2*j-1)) for j in range(1, n+1))
    return lo, lo + v**(n+1) / ((2*n+2)*(2*n+1)*(1-v))


def minus(x, y):
    return x[0]-y[1], x[1]-y[0]


def root(x):
    d = 10**16
    n = isqrt((x*d*d).numerator // (x*d*d).denominator)
    return F(n, d), F(n+1, d)


def run():
    a, p, y = F(1, 5), F(9, 20), F(27, 200)
    h, d, eps = F(7, 19), F(3, 25), F(1, 1000)
    s = p*d/(1+h/3)
    k = (h+F(1, 3))/(1+h/3)
    n = 1+h*h+2*h/3
    check(k == F(5, 8), "slope")
    check(F(7, 10) * min(p-y, 1-2*p) > 2*eps, "noise")
    check((p-y)*F(7, 10) > 2*s*(1+h) + 2*eps, "plane")
    w = p, (1-p)/2, (1-p)/2
    u = a+d, a-p*d/(1-p)+eps/w[1], a-p*d/(1-p)-eps/w[2]
    v = a-k*d, a+p*k*d/(1-p), a+p*k*d/(1-p)
    check(len(set(u)) == 3 and sum(w) == 1, "three columns")
    for law in (u, v):
        check(sum(t*z for t, z in zip(law, w)) == a, "mean")

    def gap(squared, reference):
        sums = tuple(sum(t*g(z)[j] for t, z in zip(w, squared)) for j in (0, 1))
        return minus(sums, g(reference))

    r = gap([x*x for x in u], a*a)
    q = gap([x*x for x in v], a*a)
    info = gap([x*x+z*z for x, z in zip(u, v)], 2*a*a)
    base = minus(minus(info, r), q)
    check(0 < r[1] < 3*q[0] and q[1] < 3*r[0], "interior profile")
    rad = root(3*q[0]*r[0])[0], root(3*q[1]*r[1])[1]
    gain = minus(tuple((3*q[i]+r[i])/2 for i in (0, 1)), rad)
    corr = F(7, 48) * 8*y*y*s*s*n/(1-a*a)
    for name, val, lo, hi in (
        ("matched", r, 617428, 617429), ("crossed", q, 239477, 239478),
        ("first estimate", base, -8267, -8266), ("profile gain", gain, 1912, 1913),
        ("commutator term from the plane", (corr, corr), 7070, 7090)):
        check(lo < 10**8*val[0] <= 10**8*val[1] < hi, name)
        print(name, lo, hi, "times 10^-8 nats")
    check(base[1]+gain[1] < 0 and base[0]+gain[0]+corr > F(7, 10**6), "gap")
    print("Verified G > 7 times 10^-6 nats.")


if __name__ == "__main__":
    run()
