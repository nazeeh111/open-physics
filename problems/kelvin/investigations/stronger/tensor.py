"""Rational checks for the periodic tensor comparison. No third-party packages."""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")

h = F(3, 25)
p = F(111, 2)
r = F(39, 50)
lam = F(4, 5)
d = F(3, 250)
u = F(273, 1000)
rt23 = F(817, 1000)
rt3 = F(1733, 1000)
moment1, moment2 = F(36, 35)*h, F(6, 5)*h*h


def root(x):
    """A rational upper bound on the square root."""
    assert x >= 0
    scale = 10**10
    return F(1+isqrt(x.numerator*scale**2//x.denominator), scale)


def local(x0, x1, w0, w1):
    """Upper bound on the normalized cost throughout a closed rectangle."""
    z = F(3, 2)/(h*h*p)*(1-(2*w0-1)**2)
    b, t = x1*z, (1-x0)*z
    a = u*b+root(2*b+F(10, 27)*b*b)
    flux = F(6, 5)*(1+b/3)+F(3, 4)*root(F(13, 25)-F(1, 3))*a
    n2 = F(9, 16)*F(13, 25)+F(9, 40)+F(27, 400)
    flux += (3/h)*root(w1*n2/3)
    wall = root((1-x0)*(4*flux+F(39, 10)*t))
    bulk = root(F(12, 5)*x1)*(u*root(b)+root(2+F(10, 27)*b))
    return (wall+bulk)**2


def verify(x0, x1, w0, w1, depth=0):
    """Cover the full domain by bisection, with outward bounds at every leaf."""
    value = local(x0, x1, w0, w1)
    if value <= p:
        return 1, depth, value
    assert depth < 36
    if x1-x0 > w1-w0:
        m = (x0+x1)/2
        a, b = verify(x0, m, w0, w1, depth+1), verify(m, x1, w0, w1, depth+1)
    else:
        m = (w0+w1)/2
        a, b = verify(x0, x1, w0, m, depth+1), verify(x0, x1, m, w1, depth+1)
    return a[0]+b[0], max(a[1], b[1]), max(a[2], b[2])


def margin(lo, B):
    """A lower bound on the final separation for every bulk cost in [lo,B]."""
    T = d-lo
    A = 3*root(T*(2+2*d-T))+F(10, 3)*B
    A += rt23/3*(3*u*B+root(F(18, 5)*B+F(10, 3)*B*B))
    C = F(3, 5)-F(3, 2)*(1+d)*moment1+(F(1, 2)-B)*moment2
    C -= (2+h)*root(F(3, 2)*B*(1+d)*moment1*moment2)
    C -= (2+2*h)*rt3*(u+root(F(19, 27)))*B*moment1
    tail = 3*((1-lam/2)*(1-r**5)/5-r*(1-r**4)/4+lam*r*r*(1-r**3)/6)
    return (1-lam/2)*C-tail-F(3, 10)*r*A-F(3, 20)*p*d/lam


def main():
    assert u**2 > F(2, 27) and rt23**2 > F(2, 3) and rt3**2 > 3
    assert (2+2*h)**2 < 8 and 0 < r < 1 and 0 < lam < 1
    leaves, depth, upper = verify(F(0), F(1), F(1, 2), F(1))
    print("local bound", p, "rectangles", leaves, "maximum depth", depth,
          "largest upper x 10^9 up", -(-upper*10**9//1), flush=True)
    n = 2000
    gap = min(margin(d*i/n, d*(i+1)/n) for i in range(n))
    print("global bins", n, "separation x 10^9 down", gap*10**9//1)
    assert gap > 0
    # Lower bound in Machin's identity by alternating series.
    pi = 16*sum(F((-1)**i, (2*i+1)*5**(2*i+1)) for i in range(4))-F(4, 239)
    assert (1+d)**3*36*pi > F(2447, 500)**3
    print("relative gain", d, "full density greater than 4.894")


if __name__ == "__main__":
    main()
