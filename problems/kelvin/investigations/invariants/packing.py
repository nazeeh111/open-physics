"""Rational angular, packing and final endpoint checks."""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Leave assertions enabled")

d = F(153, 100)
t = F(1, 500)
end = F(345, 10**6)


def multiply(p, q):
    out = [F(0)]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return out


def delsarte(theta, even, roots, n):
    x = F(theta, 100)
    poly = [-x, F(1)]
    if even:
        poly = multiply(poly, [F(1), F(1)])
    for root in roots:
        for j in range(2):
            poly = multiply(poly, [F(root, 1000), F(1)])
    basis = [[F(1)], [F(0), F(1)]]
    for j in range(1, len(poly)-1):
        current = [F(0)]+[(2*j+1)*u/(j+1) for u in basis[-1]]
        for i, v in enumerate(basis[-2]):
            current[i] -= j*v/(j+1)
        basis.append(current)
    value = sum(poly)
    for j in range(len(poly)-1, -1, -1):
        a = poly[j]/basis[j][j]
        assert a > 0
        for i, v in enumerate(basis[j]):
            poly[i] -= a*v
    assert all(x == 0 for x in poly)
    assert n < value/a < n+1
    print("cosine", x, "count bound x10^5 up", -(-(value/a)*10**5//1))
    return x, n


def main():
    # Cost in the overlap of two unit balls. The cross-section
    # integral for the cap begins at distance d/2 from its center.
    assert F(7, 10)*(1-d/2)**3*(1+d/2)/4 > 2*t
    assert end < F(1, 50)**2 and F(21, 20)*F(49, 50)**2 > 1
    table = [
        delsarte(72, False, (886, 447, -166), 24),
        delsarte(73, True, (836, 400, -195), 25),
        delsarte(74, True, (805, 358, -223), 26),
    ]
    total = F(0)
    N = 1000
    for i in range(1, N+1):
        s = i*end/N
        a = F(isqrt((s*10**20)//1)+1, 10**10)
        b = s/(3*t)+t/F(13, 10)
        assert a < F(1, 50) and b < F(1, 10)
        R = 2*(1+b)
        assert (R/d)**2 < 1+R/d
        cosine = 1-d*d/(2*R*R)
        count = next(n for x, n in table if x >= cosine)
        total += end/N*(1-count*(a+b)/(2*(1+b)))
    print("per good center x10^10 down", total*10**10//1)
    average = total/(1+total/t)
    assert average > F(1527, 10**7)
    print("mean truncated cost x10^10 down", average*10**10//1)
    pi = 16*sum(F((-1)**i, (2*i+1)*5**(2*i+1)) for i in range(4))-F(4, 239)
    sigma = F(159, 500)
    factor = F(716, 100)
    assert (factor*sigma)**6 < 8*(4*pi/3)**2
    extra = average*F(403, 1000)*F(17, 25)*factor
    assert extra > F(2996, 10**7)
    print("additive gain x10^10 down", extra*10**10//1)
    base = F(5111022366888, 10**12)
    assert base+extra > F(511131, 10**5)
    assert base+extra > F(511132, 10**5)
    print("with the heavy-label certificate, full density > 5.11132")
    residual = F(5111225676158, 10**12)
    assert residual+extra > F(5111525, 10**6)
    print("with the residual-mass certificate, full density > 5.111525")


if __name__ == "__main__":
    main()
