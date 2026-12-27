"""A rational, scalar check of the sample band via ordinary interval boxes.

The calculation uses the four original vertex arrays and the binomial
coefficients of the mixed entropy. It does not call Lean or use the
Taylor model. Kernel verification of the band is separate.
"""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import argparse
import re


def require(test, reason):
    if not test:
        raise ValueError(reason)


def decode(source):
    text = source.read_text()
    require(text.count("def rB01_0001 : Entry :=") == 1, "first record")
    row = text.split("def rB01_0001 : Entry :=")[1].split("def rB01_0002")[0]
    header = re.search(r"⟨⟨(\d+),(\d+),(\d+),(\d+)⟩,\.bounded,", row)
    require(header, "expected bounded trial")
    x0, x1, z0, z1 = map(int, header.groups())
    require(0 < x0 < x1 <= z0 < z1 and x1*x1 + z1*z1 < 10**16, "geometry")
    _, packed = re.findall(r"0x[0-9a-f]+", row)
    word = int(packed, 16)
    require(word.bit_length() <= 4 * 54 * 64, "unexpected coefficient data")

    def read(i):
        a = (word >> (64*i)) & (2**64-1)
        return F((a >> 1) * (-1 if a & 1 else 1), 10**11)

    corners = [[read(4*i+j) for j in range(4)] for i in range(54)]
    require(corners[0][0] == F(98720227615, 10**11), "weight at the first vertex")

    def point(u, v):
        x = ((1-u)*x0+u*x1)/10**8
        z = ((1-v)*z0+v*z1)/10**8
        params = [(1-u)*((1-v)*a+v*b) + u*((1-v)*c+v*d) for a,b,c,d in corners]
        return (x, z, *params)

    return point


def costs(s, t, order):
    # For degree j, expand (s+t)^(j+2) and remove the two pure powers.
    # At k=0 the separate price 79/100 is subtracted. The two
    # derivatives introduce the factors k+1 and j-k+1.
    K = D = W = F(0)
    for j in range(order):
        for k in range(j+1):
            a = F(comb(j+2, k+1), j+2) if k else F(21, 100)
            value = s**k*t**(j-k)*a/(2*j+3)
            K += value
            D += value*(k+1)
            W += value*(j-k+1)
    return K, D, W


class Box:
    __slots__ = ("l", "h")

    def __init__(self, a, b=None):
        self.l = F(a)
        self.h = self.l if b is None else F(b)
        require(self.l <= self.h, "reversed interval")

    def __neg__(self):
        return Box(-self.h, -self.l)

    def __add__(self, other):
        other = as_box(other)
        return Box(self.l+other.l, self.h+other.h)

    __radd__ = __add__

    def __sub__(self, other):
        return self + -as_box(other)

    def __rsub__(self, other):
        return as_box(other) + -self

    def __mul__(self, other):
        other = as_box(other)
        terms = [self.l*other.l, self.l*other.h, self.h*other.l, self.h*other.h]
        return Box(min(terms), max(terms))

    __rmul__ = __mul__

    def square(self):
        if self.l < 0 < self.h:
            return Box(0, max(self.l**2, self.h**2))
        return self*self


def as_box(a):
    return a if isinstance(a, Box) else Box(a)


def ends(i, n):
    return F(i,n), F(i+1,n)


def formula(point, i, j, n):
    # Bilinear data lie in the hull of their values at the four vertices.
    vertices = [point(u,v) for u in ends(i,n) for v in ends(j,n)]
    X, Z, *p = [Box(min(a), max(a)) for a in zip(*vertices, strict=True)]
    s, t = X.square(), Z.square()
    radius = s.h+t.h
    require(0 <= radius < 1 and Z.l > 0, "disk and scale")
    lo, hi = costs(s.l,t.l,4), costs(s.h,t.h,4)
    tail = radius**4/(1-radius)
    K, D, W = [Box(a,b+tail) for a,b in zip(lo,hi,strict=True)]
    H, P, Q = t*p[0], Z*p[23], Z*p[24]
    require(H.l > 0, "trial weight")
    A, B, C = p[27:30]

    def verify(u):
        a = u-X
        S = a.square()
        T = H*s*W+Q*S+P*a
        L = 2*T-H*s*K-2*H*X*D*a-S*(A+B*a+C*S)
        q = u.square()
        # K(q,v) >= 7/100 + q/5 from the first two nonnegative terms.
        det = H*q*(F(69,1000)+F(199,1000)*q)*L-T.square()
        return L.l, det.l

    return verify


def verify(source):
    require(costs(F(0), F(0), 4) == (F(7,100),)*3, "zero argument")
    require(costs(F(1,4), F(0), 2)[0] == F(7,100)+F(1,20), "linear term")
    point = decode(source)
    values = []
    n = 12
    for i in range(n):
        for j in range(n):
            test = formula(point,i,j,n)
            for k in range(n):
                u = Box(*(F(-1,2)+q/64 for q in ends(k,n)))
                values.append(test(u))
    a, b = map(min, zip(*values, strict=True))
    require(len(values) == 1728, "incomplete subdivision")
    require(a >= F(86716490,10**12) and b >= F(45424,10**12), "lower bounds")
    print("B01 first record, 1728 rational boxes, B and determinant positive.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", type=Path)
    verify(parser.parse_args().record)
