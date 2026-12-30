"""Second calculation of the symmetric-sector coefficients over Gaussian integers.

The input has eight coordinates, one amplitude per Hamming weight. No
complex machine arithmetic or application of a 128-dimensional operator.
"""
from itertools import product
from math import comb

A = range(3)
ONE, ZERO, I = (1, 0), (0, 0), (0, 1)


def require(ok):
    if not ok:
        raise ArithmeticError("spin identity")


def mul(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, b*c+a*d


def scal(k, x):
    return k*x[0], k*x[1]


def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def spin(r, u):
    # On strings of weight j the incoming amplitudes are from weights j-1
    # and j+1. For Y their phases are i and -i respectively.
    if r == 2:
        return [scal(7-2*j, x) for j, x in enumerate(u)]
    w = [ZERO]+u+[ZERO]
    z = [plus(scal(j, w[j]), scal((7-j)*(1-2*r), w[j+2])) for j in range(8)]
    return [mul(I, v) for v in z] if r else z


def q(i, j, u):
    a, b = spin(i, spin(j, u)), spin(j, spin(i, u))
    return [plus(x, scal(-21, y) if i == j else z) for x, y, z in zip(a, u, b)]


def inner(a, b):
    s = ZERO
    for j, ((x, y), v) in enumerate(zip(a, b, strict=True)):
        s = plus(s, scal(comb(7, j), mul((x, -y), v)))
    return s


def direct(r, bit):
    if r == 2:
        return bit, (1-2*bit, 0)
    return 1-bit, (0, 2*bit-1) if r else ONE


def acted(u, r, j):
    b, phase = direct(r, j)
    return [mul(phase, x) for x in spin(r, u[b])]


def check():
    u = [(5, 0), ZERO, ZERO, ZERO, ONE, ZERO, ZERO, ZERO]
    U = (u, u[::-1])
    n = 0
    for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        for r, s, a, b in product(A, A, range(2), range(2)):
            v, w = acted(U, r, a), acted(U, s, b)
            f = (1400*(r == s)-140)
            o, z = direct(r, b)
            require(inner(v, w) == (f*(a == b), 0))
            require(inner(U[a], spin(r, w)) == scal(f*(a == o), z))
            sign = 0 if r == s else (1 if (s-r) % 3 == 1 else -1)
            h, v0 = direct(k, b)
            expected = scal(-16800*sign*(a == h), mul(I, v0))
            require(inner(v, q(i, j, w)) == expected)
            if r == s:
                value = 33600 if r == k else -16800
            else:
                value = 2800 if k in (r, s) else -5600
            require(inner(v, q(k, k, w)) == (value*(a == b), 0))
            n += 1
    print("Checked", n, "collective coefficient tuples on symmetric weight amplitudes.")


if __name__ == "__main__":
    check()
