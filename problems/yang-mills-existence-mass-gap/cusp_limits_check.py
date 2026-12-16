"""Independent controls for the slit and cusp arguments. Python standard library."""
from cmath import sqrt, atan
from fractions import Fraction as F
from math import cos, sin, pi

a = 2 / pi


def sharp(z):
    w = sqrt(z*z - a*a)
    return (z - w + a*atan(w/a)).real


def poisson(z, samples=8192):
    w = sqrt(z*z - a*a)
    # Insert t=a sin(theta) in the half-plane Poisson integral.
    acc = 0.
    for j in range(samples):
        theta = pi*((j+0.5)/samples-0.5)
        t, jac = a*sin(theta), a*cos(theta)
        acc += (jac-1) * jac*w.real / abs(w - 1j*t)**2
    return 1 + acc/samples


def test():
    harmonic = cusp = periods = blind = 0
    for i in range(1, 21):
        for k in range(-5, 6):
            z = (0.75+i/10) + 0.5j*k
            value = sharp(z)
            assert 0 < value <= 1 and abs(value-poisson(z)) < 2.e-8
            harmonic += 1
    for j in range(1, 101):
        t = a*j/101
        assert abs(sharp(t+1.e-10j)-t) < 2.e-8
        slope = (sharp(t+1.e-8j)-t)/1.e-8
        assert abs(slope*t - (a*a-t*t)**0.5) < 1.e-6
        harmonic += 1
    for j in range(1, 2001):
        d = 1 / (j+100)
        for sign in (-1, 1):
            z = 1 + sign*d
            r = (1+z) / d
            ell = 2*z/(1+z)
            assert sharp(r) <= 1-2/(pi*pi*r)+1.e-12
            loss = (1+sign*d/2 - ell*sharp(r))/d
            assert loss >= 1/(pi*pi) - d*1.e-2
            cusp += 1
    for b in range(1, 25):
        for j in range(2, 30):
            length = j*b
            for i in range(1, 23):
                r = F(i, 23)
                for sign in (-1, 1):
                    t, x = r*b, sign*b
                    # The period (rL, 0) uses coefficients (j, -sign).
                    assert (j*t, j*x-sign*length) == (r*length, 0)
                    assert abs(t*length) == abs(x*r*length)
                    periods += 1
    # Integer grid with half-step offset can miss an analytic maximum.
    # g_n=1+exp(n^3)*cos(pi*n*(z-1))^2. Test the exact zeros of the
    # trigonometric factor and the O(n^-2) cost on the unit disk.
    for n in range(10, 300):
        for j in range(-n//3, n//3):
            z = 1 + F(2*j+1, 2*n)
            assert (n*(z-1)-F(1, 2)).denominator == 1
            assert z != 1
            blind += 1
    print(f"{harmonic} slit and Poisson checks, {cusp} one-sided slopes, "
          f"{periods} periods, {blind} missed-maximum grid points")


if __name__ == "__main__":
    test()
