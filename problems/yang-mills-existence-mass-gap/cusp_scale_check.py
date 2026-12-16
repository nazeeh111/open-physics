"""Exact grid and rescaling identities for the oblique transfer comparison."""
from fractions import Fraction as F
from math import isqrt


def grid():
    count = nondividing = 0
    for m in (4, 8, 24, 36):
        for den in range(1301, 820401, 809):
            # h=1/den without any divisibility along the sequence.
            d, j = 1, 2
            while d*j <= isqrt(den):
                d *= j
                j += 1
            mult = m*den//(4*d)
            M = F(4*d*mult, den)
            assert 0 <= m-M < F(4*d, den)
            assert den*(m-M)**2 < 16
            if M < m:
                nondividing += 1
            for b in range(5, j):
                for a in [-1, 1]:
                    y = F(a, b)
                    x, t = M*y/2, M*(1+y/2)
                    assert (x*den/2).denominator == 1
                    assert ((t+x)*den/4).denominator == 1
                    assert M/t == 2/(2+y)
                    assert M*(t+x)/(t*abs(x)) == 4*(1+y)/((2+y)*abs(y))
                    count += 1
    assert nondividing > 0 and count > 0
    return count, nondividing


def scales():
    kappas = (F(1, 10), F(1, 5), F(2, 3))
    cases = flat = 0
    for k in kappas:
        for j in range(-99, 100):
            y = F(j, 400)
            loss = 1+y/2-k*abs(y)/2-2*(1+y)/(2+y)*(1-k*abs(y)/(2+y))
            assert loss == y*y*(2+y-k*abs(y))/(2*(2+y)**2) >= 0
            cases += 1
    for j in range(2, 101):
        n = 4*(7*j+3)
        m = j*n
        for i in range(1, 51):
            r = F(i, 11)
            if 1 <= r*j <= j*j:
                assert n <= int(r*m) <= j*j*n
                flat += 1
    return cases, flat


if __name__ == "__main__":
    print("aligned rational aspects and nondividing scales", grid())
    print("loss identities and rescaling windows", scales())
