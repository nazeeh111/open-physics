"""Rational checks for the strengthened tensor comparison. Standard library only."""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")

h = F(1, 10)
p = F(637, 10)
r = F(9, 10)
d = F(869, 50000)
rate = F(318, 5)
slope = F(17, 4)
price = F(91, 500)
extra = F(1, 40)
fraction = F(11, 1000)
u = F(273, 1000)
rt3 = F(1733, 1000)
m1, m2 = F(36, 35)*h, F(6, 5)*h*h
rebate = F(5, 2)*m1


def root(x):
    assert x >= 0
    scale = 10**11
    return F(isqrt(x.numerator*scale**2//x.denominator)+1, scale)


def power(x):
    """Return an upper bound on x^(3/5), by integer bisection."""
    assert 0 <= x <= 1
    scale = 10**10
    target = x.numerator**3*scale**5//x.denominator**3
    lo, hi = 0, scale+1
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**5 <= target:
            lo = mid
        else:
            hi = mid
    assert hi**5*x.denominator**3 >= x.numerator**3*scale**5
    return F(hi, scale)


def norm():
    def square_sum(x):
        # Maximal sum of the squares of the eigenvalues of the Gram matrix.
        u = min(F(3, 5), 1-2*x)
        return F(9, 16)*min(F(1, 2), x**2+u**2+(1-u-x)**2)+F(117, 400)
    bound = F(43, 100)
    assert square_sum(F(1, 10)) < 3*bound**2
    top = F(0)
    for i in range(200):
        x0, x1 = F(i, 2000), F(i+1, 2000)
        a = (square_sum(x0)-(F(3, 20)+F(3, 4)*x0)**2)/2
        b = (F(3, 20)+F(3, 4)*x1)**2
        assert a > b
        av = sum(power(a+(b-a)*F(2*j+1, 64)**2) for j in range(32))/32
        top = max(top, av)
    assert top**5 < bound**6
    print("flux moment x 10^10 up", -(-top*10**10//1), flush=True)


def geometric(s0, s1, w0, w1):
    z = F(3, 2)/(h*h*(p-5*s1))*(1-(2*w0-1)**2)
    b, e = s1*z, (1-s0)*z
    a = u*b+root(2*b+F(10, 27)*b*b)
    flux = F(6, 5)*(1+b/3)+F(3, 4)*root(F(1, 6))*a+3/h*F(43, 100)*root(w1)
    wall = root((1-s0)*(4*flux+F(39, 10)*e))
    bulk = root(F(12, 5)*s1)*(u*root(b)+root(2+F(10, 27)*b))
    return p-5*s1-(wall+bulk)**2


def bulk(z):
    return F(12, 5)*(u*root(z)+root(2+F(10, 27)*z))**2


def penalty(a):
    x = min(F(1), F(3, 10)*a)
    return 10*(2*r*x-max(F(0), x+r-1)**2)


def joint(z0, z1, q0, q1):
    c = F(16, 15)*q1
    v = bulk(z1)
    lam = (c+v+5+root((c-v-5)**2+4*c*v))/2
    cost = (1-fraction)*min(p, lam)
    a = root(z1*(q1+F(4, 27)))+F(34, 25)*z1
    return (rate-cost)*z0+price*q0+extra-penalty(a)


def verify(test, scale, x0, x1, y0, y1, depth=0):
    value = test(x0, x1, y0, y1)
    if value >= 0:
        return 1, depth, value
    assert depth < 60, (test.__name__, x0, x1, y0, y1, value)
    if scale*(x1-x0) > y1-y0:
        m = (x0+x1)/2
        a, b = verify(test, scale, x0, m, y0, y1, depth+1), verify(test, scale, m, x1, y0, y1, depth+1)
    else:
        m = (y0+y1)/2
        a, b = verify(test, scale, x0, x1, y0, m, depth+1), verify(test, scale, x0, x1, m, y1, depth+1)
    return a[0]+b[0], max(a[1], b[1]), min(a[2], b[2])


def margin(lo, B):
    C = F(3, 5)-F(3, 2)*(1+d)*m1+(F(1, 2)-B)*m2
    C -= (2+h)*root(F(3, 2)*B*(1+d)*m1*m2)
    C -= (2+2*h)*rt3*(u+root(F(19, 27)))*B*m1
    tail = 3*((1-r**5)/5-r*(1-r**4)/2+r*r*(1-r**3)/3)
    return 10*(C-tail)-3*rate*d+3*slope*lo-6*price*(1+d)-extra


def main():
    assert rt3**2 > 3 and u**2 > F(2, 27)
    assert F(10, 9)+root(F(2, 3))/3*(u+root(F(10, 27))) < F(34, 25)
    assert (2+2*h)**2 <= 6
    norm()
    zmax = F(14, 5)
    qmax = F(65)
    assert 0 < r < 1 and (1-fraction)*p <= rate and slope <= 5
    assert qmax*price > penalty(4)+(p-rate)*zmax
    assert (rate-slope)*zmax > F(3, 2)/h**2+penalty(4)
    assert fraction*(qmax+zmax)/3 <= rebate
    assert 5*(1-fraction)-5*fraction*bulk(zmax) >= slope
    for test, scale, x, y0, y1 in [(geometric, 1, F(1), F(1, 2), F(1)),
                                   (joint, 30, zmax, F(0), qmax)]:
        n, depth, least = verify(test, scale, F(0), x, y0, y1)
        print(test.__name__, "rectangles", n, "depth", depth,
              "smallest margin x 10^12 down", least*10**12//1, flush=True)
    n = 2000
    bottom = min(margin(d*i/n, d*(i+1)/n) for i in range(n))
    assert bottom > F(3, 1000)
    print("global margin x 10^10 down", bottom*10**10//1)
    pi = 16*sum(F((-1)**i, (2*i+1)*5**(2*i+1)) for i in range(4))-F(4, 239)
    assert 36*pi*(1+d)**3 > F(123, 25)**3
    print("relative gain", d, "full density greater than 4.92")


if __name__ == "__main__":
    main()
