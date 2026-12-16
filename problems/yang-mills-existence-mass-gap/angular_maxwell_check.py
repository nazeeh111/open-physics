"""Finite determinants, volume cancellation and the shifted Maxwell integral."""
from itertools import product
from math import pi, log, sin, cos, asinh, exp, sqrt, fsum


def check():
    count = angles = wrong = 0
    constant = pi**3/4/(2*pi)**1.5/(2*pi*pi)
    assert abs(constant-1/(2**4.5*sqrt(pi))) < 1e-15
    assert abs(2**4.5*constant-1/sqrt(pi)) < 1e-15
    for l, m in product(range(3, 10), range(3, 16)):
        v = (l**3)*m
        assert abs(1.5*log(v)-6*log(m)-4.5*log(l/m))<1e-12
        assert abs(fsum(log(4*sin(pi*j/m)**2) for j in range(1,m))-2*log(m))<1e-11
        for point in product(range(l), repeat=3):
            if not any(point):
                continue
            e = 2*asinh(sqrt(sum(sin(pi*k/l)**2 for k in point)))
            phi = 2*pi*sum(i*j for i,j in zip((1,2,-1),point))/l
            raw = fsum(log(4*sin((2*pi*j-phi)/(2*m))**2+
                           4*sum(sin(pi*k/l)**2 for k in point))
                       for j in range(m))
            x = exp(-m*e)
            reduced = log(1-2*x*cos(phi)+x*x)
            assert abs(raw-m*e-reduced)<1e-10
            wrong += int(abs(raw-m*e-2*reduced)>1e-7)
            count += 1
    for t, w in product((1., 2., 4., 9.), (0., .1, 1., 12.)):
        v = fsum(6/(j*j*pi*pi)*t/(j*j*(t*t+w*w)**2) for j in range(1, 30001))
        exact = pi*pi/15*t/(t*t+w*w)**2
        assert abs(v/exact-1)<2e-13
        angles += 1
    assert wrong > 100
    print(count, "determinants,", wrong, "wrong powers,", angles, "angular integrals")


if __name__ == "__main__":
    check()
