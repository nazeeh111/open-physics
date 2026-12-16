"""Heat quotient controls and exact volume-normalization checks."""
from math import cos, sin, exp, pi, fsum
from fractions import Fraction as Q
from itertools import product


def moments(a, t):
    k, l = exp(-t/2), exp(-2*t)
    v, c, d, wrong = [], [], [], []
    for i in range(256):
        x = i*pi/128
        q, qp, qpp = 1+a*k*cos(x), -a*k*sin(x), -a*k*cos(x)
        g = k*cos(x)+a*(1+l*cos(2*x))/2
        gp, gpp = -k*sin(x)-a*l*sin(2*x), -k*cos(x)-2*a*l*cos(2*x)
        f = g/q
        fp = (gp-qp*f)/q
        fpp = (gpp-qpp*f-2*qp*fp)/q
        H = qpp/q-(qp/q)**2
        v.append((f-a/2)**2*q)
        c.append(fp**2*q)
        d.append((2*H*fp**2-fpp**2)*q)
        wrong.append(-fpp**2*q)
    return tuple(fsum(u)/len(u) for u in (v,c,d,wrong))


if __name__ == "__main__":
    tests = missed = scales = 0
    for a, t in product((.1, .25, .5, .7, .8), (0., .1, .3, .7, 1., 1.8, 3.)):
        val, c, d, wrong = moments(a,t)
        h = 1e-5
        lo, hi = moments(a,t-h), moments(a,t+h)
        assert abs((hi[0]-lo[0])/(2*h)+c) < 1e-8
        assert abs((hi[1]-lo[1])/(2*h)-d) < 1e-8
        missed += abs(wrong-d)>1e-7
        tests += 1
    assert missed >= 20
    for N, n in product(range(16, 258), range(2, 13)):
        L = N-2*((7*N+15)//16)
        if L < 1:
            continue
        d = n**3*(4*L+3)
        assert 4*L*n**3 <= d <= 7*L*n**3
        assert Q(7*N,8) <= N-L < Q(7*N,8)+2
        scales += 1
    assert Q(2,3)<Q(7,8)**3
    print(tests, "heat derivatives,", missed, "missing density-Hessian errors,", scales, "scale checks")
