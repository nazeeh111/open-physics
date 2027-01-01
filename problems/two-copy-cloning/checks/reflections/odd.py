#!/usr/bin/env python3
"""Strict rank-two bounds for the odd axis and T_minus, 0 < y <= 16/5.

Run python3 -IB odd.py alongside hermitian.py. All arithmetic is exact.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from runpy import run_path


def lower_gate():
    """Certify the affine lower bound from a single real rank-one normal."""
    # For 0 < y <= 1, reuse suffices. For 1 <= y <= 2 use (2,-4,1,0).
    # P1 has degree at most four in y, so five evaluations prove identity.
    R, h = Q(3, 2), Q(5, 2)
    D = 2 + R*R
    N = D + h*h
    E = 1 + R
    C = D + h*(2-R)
    B = D*(2+R+h)
    terms = (-57899300, -218333209, 79680783, 40868793, 4084101)
    for y in range(1, 6):
        S, T = 30+y, 20
        L = y*N + 4*D
        J = y*N*N + 16*D*h*h
        z = D*S - E*E*T
        w = 4*D*N*N*S - (B+h*C)**2*T
        p0 = 4*L*z - T*y*C*C
        p1 = p0*(J*w - T*y*N*N*(B-h*C)**2) - 8*z*T*y*h*h*E*E*N*N*J
        if 32*p1 != 289*sum(c*(y-1)**i for i, c in enumerate(terms)):
            raise ArithmeticError("rank-one affine comparison")
    if terms[0] >= 0 or terms[1] + sum(max(c, 0) for c in terms[2:]) >= 0:
        raise ArithmeticError("quartic sign")


def tests(P, high, cycle):
    """Use variables u=(a+b)/2, v=(a-b)/2, r and y, in this order."""
    u, v, r, y = (P({tuple(int(i == j) for i in range(4)): 1}) for j in range(4))
    a, b = u+v, u-v
    N = 1 + r*r
    D, E = y*N + 4, y*N + 4*r*r
    K, K3 = y*N*N + 4*(1-r*r)**2, (y+4)*N*N
    S, T = (2*(y+2), y+3) if cycle else (30+y, P.of(20))
    c, g = b+r, 1+r*a
    ip, im = 3-a*a, 3-b*b
    Y, Z = (r*c+g)**2, (r*c-g)**2
    if not high:
        # Use the full ellipse for the scalar test, once per y interval.
        scalar = 4*S*D*E*K*K3 - y*T*(Y*D*E*K3 + Z*D*E*K + ip*D*K*K3 + r*r*im*E*K*K3)
        yield "axis", scalar

    # Each admissible pair is dominated by one of these rational pairs.
    # C is the common denominator of the coordinates i=I/C and j=J/C.
    C = 48
    B = 27*u*u - 48 if high else 2*(1-a*b)**2
    d = 3 if high else 2
    for k in range(d):
        I = 24*ip - k*B
        J = 24*im - (d-1-k)*B
        # Conjugate the slack by diag(sqrt(i), sqrt(j), sqrt(2)),
        # then clear rows by 4CET, 4CDT and 4CDEKT. The minors extend
        # continuously to i=0 or j=0.
        p = 4*C*E*S - T*(2*E*J + C*y*c**2)
        q = 4*C*D*S - T*(2*D*I + C*y*g**2)
        z = 4*C*E*D*K*S - y*T*(2*D*K*I + 2*r*r*E*K*J + C*E*D*Y)
        x12, x13 = -2*E*T*J, -2*C*T*y*c
        x21, x23 = -2*D*T*I, -2*C*T*y*r*g
        x31, x32 = -D*K*T*y*c*I, -E*K*T*y*r*g*J
        m = p*q - x12*x21
        det = m*z + x13*(x21*x32-q*x31) + x23*(x12*x31-p*x32)
        yield "diag"+str(k), p
        yield "minor"+str(k), m
        yield "det"+str(k), det


def excluded(box):
    lo, hi = box[0]
    v, V = box[1]
    w = max(v, -V, Q(0))
    return w > hi or lo*lo + 2*w*w > 2


def domain(tag, high, cycle):
    box = [(0, 3, 2), (-1, 1, 1), (0, 1, 1), (10, 16, 5) if cycle else (0, 2, 1)]
    if tag != "axis":
        box[0] = (16, 17, 12) if high else (0, 4, 3)
        if high:
            box[1] = (-1, 1, 3)
    return box


def verify(helpers, tag, poly, high, cycle):
    initial = domain(tag, high, cycle)
    table, degree = helpers["bern"](poly, initial)
    count = [0, 0, 0]
    n = degree[3]

    def walk(data, box, depth):
        count[2] = max(count[2], depth)
        if excluded(box):
            count[1] += 1
            return
        m = min(data)
        # y is the last index and is never bisected. On [0,2], a
        # positive last layer suffices for every y>0 if the rest are
        # nonnegative. This retains the singular corner y=r=0.
        if m > 0 or (not cycle and m == 0 and min(data[n::n+1]) > 0):
            count[0] += 1
            return
        if depth >= 42:
            raise ArithmeticError((tag, high, cycle, box))
        axis = depth % 3
        lo, hi = box[axis]
        mid = (lo+hi)/2
        for side, span in enumerate(((lo, mid), (mid, hi))):
            child = box.copy()
            child[axis] = span
            rows = helpers["half"](degree[axis], side)
            walk(helpers["transform"](data, degree, axis, rows), child, depth+1)

    walk(table, [(Q(x, d), Q(z, d)) for x, z, d in initial], 0)
    return tuple(count)


def run(helpers):
    lower_gate()
    print("Quartic for the real normal (2,-4,1,0) passed.")
    print("y range     u range   test        positive  excluded  depth")
    total = 0
    for cycle, high in product((False, True), repeat=2):
        for tag, p in tests(helpers["P"], high, cycle):
            pos, out, depth = verify(helpers, tag, p, high, cycle)
            band = "2..16/5" if cycle else "0+..2"
            part = "all" if tag == "axis" else ">=4/3" if high else "<=4/3"
            print(f"{band:12}{part:10}{tag:10}{pos:10}{out:10}{depth:7}", flush=True)
            total += 1
    if total != 32:
        raise ArithmeticError("missing comparisons")
    print("All 32 comparisons are strict.")


if __name__ == "__main__":
    run(run_path(str(Path(__file__).with_name("hermitian.py"))))
