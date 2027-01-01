"""Joint estimate with the local bound of tensor.tex. Python standard library."""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")

h = F(3, 25)
p = F(111, 2)
r = F(4, 5)
d = F(77, 5000)
rate = F(56)
price = F(21, 100)
extra = F(1, 40)
u = F(273, 1000)
rt3 = F(1733, 1000)


def root(x):
    assert x >= 0
    scale = 10**11
    return F(isqrt(x.numerator*scale**2//x.denominator)+1, scale)


def penalty(a):
    x = min(F(1), F(3, 10)*a)
    return 10*(2*r*x-max(F(0), x+r-1)**2)


def gap(z0, z1, q0, q1):
    # S^2 <= z times the minimum of the two bounds. Carry -rate*z
    # in this product to keep the coefficient nonpositive.
    term = F(16, 15)*q1+F(12, 5)*(u*root(z1)+root(2+F(10, 27)*z1))**2
    a = root(z1*(q1+F(4, 27)))+F(34, 25)*z1
    return (rate-min(p, term))*z0+price*q0+extra-penalty(a)


def verify(z0, z1, q0, q1, depth=0):
    value = gap(z0, z1, q0, q1)
    if value >= 0:
        return 1, depth, value
    assert depth < 64
    if 30*(z1-z0) > q1-q0:
        m = (z0+z1)/2
        a, b = verify(z0, m, q0, q1, depth+1), verify(m, z1, q0, q1, depth+1)
    else:
        m = (q0+q1)/2
        a, b = verify(z0, z1, q0, m, depth+1), verify(z0, z1, m, q1, depth+1)
    return a[0]+b[0], max(a[1], b[1]), min(a[2], b[2])


def main():
    assert rt3**2 > 3 and u**2 > F(2, 27)
    assert F(10, 9)+root(F(2, 3))/3*(u+root(F(10, 27))) < F(34, 25)
    assert 0 < r < 1 and p <= rate
    assert 46*price > penalty(4)
    assert F(21, 10)*rate > F(3, 2)/h**2+penalty(4)
    n, depth, least = verify(F(0), F(21, 10), F(0), F(46))
    print("joint rectangles", n, "maximum depth", depth,
          "smallest margin x 10^10 down", least*10**10//1, flush=True)
    m1, m2 = F(36, 35)*h, F(6, 5)*h*h
    C = F(3, 5)-F(3, 2)*(1+d)*m1+(F(1, 2)-d)*m2
    C -= (2+h)*root(F(3, 2)*d*(1+d)*m1*m2)
    C -= (2+2*h)*rt3*(u+root(F(19, 27)))*d*m1
    tail = 3*((1-r**5)/5-r*(1-r**4)/2+r*r*(1-r**3)/3)
    margin = 10*(C-tail)-3*rate*d-6*price*(1+d)-extra
    assert margin > F(39, 5000)
    print("global margin x 10^10 down", margin*10**10//1)
    pi = 16*sum(F((-1)**i, (2*i+1)*5**(2*i+1)) for i in range(4))-F(4, 239)
    assert 36*pi*(1+d)**3 > F(6138, 1250)**3
    print("relative gain", d, "full density greater than 4.9104")


if __name__ == "__main__":
    main()
