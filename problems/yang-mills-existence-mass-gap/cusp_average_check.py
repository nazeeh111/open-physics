"""Numerical controls for circular averaging and the tail in logarithmic units."""
from math import cos, sin, exp, fsum, pi, log, atanh


def averaged(rho, y, n=8192):
    def term(r):
        t = (r+0.5)*2*pi/n
        return abs(sin(t))*rho / (y*y-2*y*rho*cos(t)+rho*rho)
    return fsum(map(term, range(n)))/(pi*n)


def kernel(rho, y):
    return log(abs((abs(y)+rho)/(abs(y)-rho))) / (pi*pi*abs(y))


def rem(t):
    u = exp(-abs(t))
    return (u*atanh(u)) if t < 0 else (atanh(u)/u-1)


if __name__ == "__main__":
    circles = tails = substitutions = 0
    for r in [1/64, 1/16, 1/8, 1/4]:
        for f in [-12., -4., -1.5, -.2, .1, .33, .8, 1.25, 3., 6.]:
            y = r*f
            assert abs(averaged(r, y)/kernel(r, y)-1) < 1.e-6
            circles += 1
    for i in range(-260, 261):
        if i == 0:
            continue
        x = i/20
        assert rem(x) >= 0
        if abs(x) >= 1:
            assert rem(x) <= 1.2*exp(-2*abs(x))
            tails += 1
    # Substitute y=de^{-w} in K_rho(y) y dy, rho=de^{-v}.
    for j in range(1, 70):
        for i in range(1, 71):
            v, w, d = j/13, i/11, .1875
            if abs(v-w) < 1.e-6:
                continue
            y, rho = d*exp(-w), d*exp(-v)
            lhs = pi*pi * kernel(rho, y)*y*y / (2*rho)
            rhs = rem(v-w)+(v>w)
            assert abs(lhs-rhs) < 5.e-12
            substitutions += 1
    print(f"{circles} averaged kernels, {tails} tails, "
          f"{substitutions} logarithmic substitutions")
