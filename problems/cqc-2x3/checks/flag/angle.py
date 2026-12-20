"""Exact verification of the angular bounds. Standard library only."""
from fractions import Fraction as F
from itertools import pairwise

VERTICES = [(0, 210), (13, 149), (40, 101), (68, 68),
            (101, 40), (149, 13), (210, 0)]
ROWS = [(75, 2356, 1132), (375, 2202, 2307), (458, 2363, 1701),
        (758, 2238, 2026), (975, 2193, 2120), (1100, 2267, 1998),
        (1463, 2150, 2153), (1688, 2083, 2230)]


def require(test, text):
    if not test:
        raise ValueError(text)


def edges():
    last = None
    for i, ((p, q), (s, t)) in enumerate(pairwise(VERTICES)):
        k = q*s-p*t
        require(k > 0 and q > t and s > p, "bad vertex ordering")
        a = F(1000*(q-t), k)
        b = F(1000*(s-p), k)
        require(last is None or a/b < last, "slope order")
        last = a/b
        for j, (x, y) in enumerate(VERTICES):
            require(a*x+b*y >= 1000 and ((a*x+b*y == 1000) == (j in (i, i+1))),
                    "incorrect supporting line")
        yield a, b


def angular():
    cap = F(57736, 100000)
    require(cap > 0 and 3*cap**2 > 1, "wrong radical bound")
    total = F(0)
    cases = squares = 0
    for i, row in enumerate(ROWS):
        t, p, q = (F(x, 1000) for x in row)
        require(min(t, p, q) > 0, "nonpositive parameter")
        k = 3/(3+t)
        l = t/(1+t)
        d = k/(1+t)
        lo, hi = F(i, 8), F(i+1, 8)
        for j, (a, b) in enumerate(edges()):
            A, B = a*k+d-p*p, b*l+d*t*t/3-q*q
            for u,v in [(lo,lo), (lo,hi), (hi,hi)]:
                cases += 1
                rhs = (p*q+d*t*cap)*(u+v)-A-B*u*v
                if rhs >= 0:
                    squares += 1
                    require(a*b*k*l*(u+v)**2 > rhs*rhs, (i, j, u, v, rhs))
        def primitive(v):
            return (p+3*q*v)/(6*q*q*(p+q*v)**3)
        area = primitive(lo)-primitive(hi)
        require(area > 0, "integral")
        total += area
    require((len(ROWS), cases) == (8,144), "incomplete")
    require(54*total < F(1,5), "failed bound")
    print("angular values", cases, "squared tests", squares)
    print("one triangle integral", total)
    print("27 times the symmetric area below", F(19833, 100000))
    require(54*total < F(19833, 100000), "rounded bound")


if __name__ == "__main__":
    angular()
