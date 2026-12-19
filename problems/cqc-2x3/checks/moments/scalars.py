"""Exact real-variable estimates for the two reciprocal tangent inequalities
and for the reduction to the qutrit forms. All values are rational.
"""
from fractions import Fraction as F


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


X = F(1, 5)
D = F(3, 20)


def strip():
    # H(t) = atanh(t)/t and K(t) = H'(t)/t.
    def first(s):
        return F(2, 3) + F(4, 5) * s + F(6, 7) * s**2

    s = 2 * X**2
    top = first(s) + s**3 / (1 - s)
    m, n, cc = F("0.74"), F("0.145"), F("0.42")
    require(top <= m, "u derivative")
    require(top - (1 - D) * first(X**2) <= n, "v derivative")
    require(8 * X / (5 * (1 - s)**3) <= cc, "mixed term")
    a, b = F(1, 3), D / 3
    f = F("0.43")
    pmax = sum(F(1, 2*k + 3) for k in range(10))
    loss = (cc * X)**2 / 4
    require(loss < a*b, "quadratic positivity")
    require(n*n/b <= f, "equal signs")
    require(m*m*loss/(a*(a*b - loss)) <= f, "opposite signs, u")
    require(n*n*loss/(b*(a*b - loss)) <= m*m/pmax, "opposite signs, v")
    # P(u) >= 1/3. For u <= .55, P(u) <= 1/(3(1-u^2)).
    cut = F("0.55")
    require(1/(3*(1 - cut**2)) <= m*m and 2*X <= m*cut, "maximum in x")

    def poly(u):
        return sum(u**(2*k)/(2*k+3) for k in range(10))

    # For u in [l,r], the maximum v is bounded by sqrt(1-l^2).
    count = 64
    for i in range(count):
        l, r = F(i, count), F(i+1, count)
        rem = D - X*m*r - X**2*(m*m/poly(l) - 1 + f - D)
        require(rem > 0 and rem**2 > (n*X)**2*(1-l*l), ("strip", i))
    print(count, "intervals, imaginary term checked")


def lift():
    # R(a,b) = (1-a)(1-b)(1-a-b)/(2-a-b).
    c = 1 - X**2
    k = F("0.272")
    require(c - 1/(2*c)**2 >= F("0.68"), "negative derivatives")
    require(1/(2*c)**2 <= k, "diagonal remainder")
    # (A-B)^2/(A+B)^2 <= (1-c)^2/(2c)^2.
    require((1 + (1-c)**2/(2*c)**2)/2 <= 2*k, "cross remainder")
    require(2*X**2 <= F("0.29")**2, "radius")
    require(k * F("1.29")**2 <= F("0.68"), "support on disk")
    # M at (x,z) comes from all mixed powers u^(2i) v^(2j),
    # i >= 2, j >= 1, after removing u^4 v^2.
    b = X**2
    small = F(1, 5) + F(10, 28)*b + 32*b*b/(45*(1-2*b))
    require(small * X**2 <= F("0.0087"), "lift range")
    print("Real term and tilt checked")


def costs():
    l = 1 + 3 * X**2/(5*(1-X**2))
    upper = F("0.0087")
    require(l == F("1.025"), "l range")
    c = l/3 + upper
    require(c <= F("0.351"), "c range")
    p,q,r = map(F, ("0.094", "0.193", "0.204"))
    op = p + (q-p)*X + (r-p)*X + (q+r-p)*X**2
    require(op <= F("0.148"), "norm of J")
    eps = F("0.385")
    require((1+eps)*(1+(l-1)*X)**2 <= F("1.4"), "norm of L")
    require(5 * (1+1/eps)*c*c * upper <= F("0.0195"), "price of Z")
    require(3/(1-D) == F(60, 17), "odd test")
    pay = F("4.85")*X**2 + F("0.099")*(1+2*X/3+X**2)
    avail = F(1, 3) - F(3, 4)*(1+eps)*F("0.148")**2
    require(avail >= pay, "skew budget")
    print("Skew budget surplus at least", avail-pay)


if __name__ == "__main__":
    strip()
    lift()
    costs()
