"""Finite tests for calibrated-rank.tex, without gauge-theory simulation."""
from fractions import Fraction as Q
from itertools import product
from cmath import exp, pi


def check(test, label):
    if not test:
        raise ArithmeticError(label)


def moments():
    # Positive circulant transfer in the character basis.
    lam = [Q(1), Q(2, 5), Q(1, 3), Q(2, 5)]
    rows = range(len(lam))
    for k in rows:
        row = sum(float(t)*exp(2j*pi*k*n/4) for n, t in enumerate(lam))
        check(abs(row.imag) < 1e-10 and row.real > 0, "kernel positivity")
    count = 0
    strict = 0
    for w, j, gap in product((1, 2, 3), (0, 1, 3, 5), (0, 1, 4)):
        n = 2*(2*w+j)+gap+3
        for mark in range(6):
            a = [[Q((u+mark+1)*(v+1) % 5-2, 3) for v in rows]
                 for u in rows]
            for mask in range(16):
                delta = Q(0)
                cost = Q(0)
                for v in rows:
                    for u in rows:
                        ratio = (lam[u]/lam[v])**j
                        if mask >> v & 1:
                            delta += lam[v]**(n-2*w)*a[u][v]**2*(ratio-min(1, ratio))
                        cost += lam[u]**(n-2*w)*a[u][v]**2
                check(0 <= delta <= cost*Q(j, n-2*w-j), "clipping")
                strict += delta > 0
                count += 1
            mat = [[sum(a[k][u]*lam[k]**j*a[k][v] for k in rows)
                    for v in rows] for u in rows]
            width = 2*w+j
            lhs = sum(lam[u]**n*(mat[u][u]/lam[u]**width)**2 for u in rows)
            rhs = sum(lam[u]**(n-2*width-gap)*lam[v]**gap*mat[v][u]**2
                      for u, v in product(rows, repeat=2))
            check(lhs <= rhs, "diagonal comparison")
    check(strict > 0, "no downward transitions tested")
    print("PASS:", count, "subset clipping tests,", strict, "nonzero errors")
    print("PASS:", count//16, "exact diagonal inequalities")


def cuts():
    count = 0
    for x, y in product((Q(1), Q(1, 2), Q(4, 7), Q(1, 5)), repeat=2):
        for n, r, l in product((97, 104), (3, 5), (4, 7, 9)):
            # Doubled gap portions. One cut may be at half a step.
            a1, a2 = 30, 38
            b1, b2 = n-2*r-a1, n-14-a2
            check(2*r + (a1+2*l)+(b1-2*l) == n, "diameter split")
            check(14+a2+b2 == n, "other half period")
            u = (a1+a2)//2
            v = (b1+b2)//2
            for order in (1, 2, 3):
                numerator = abs(x-y)**order*x**u*y**(v-order)
                if x >= y:
                    z = y/x
                    expected = (1-z)**order*z**(l-order)
                    denom = x**(u+l)*y**(v-l)
                else:
                    z = x/y
                    expected = (1-z)**order*z**l
                    denom = x**(u-l)*y**(v+l)
                check(numerator/denom == expected, "shifted ratio")
                count += 1
    check(2*r+u+v != n, "wrong period control")
    print("PASS:", count, "diameter and spectral split tests")


def isolated_points():
    count = 0

    def dist(x, y, n):
        r = (x-y) % n
        return min(r, n-r)

    for n in (127, 128, 193):
        # One singleton at zero, including cases with an exact antipodal
        # neighbor and two other points. Cuts use integer coordinates
        # and the opposite cut can be half-integral.
        for r, u, v in product(range(-2, 3), (12, 23, 36), (15, 46, 57)):
            points = (0, n//2+r, u, (-v) % n)
            choices = [a for a in range(n)
                       if all(dist(2*a, 2*y, n) >= 4 and
                              dist(4*a-2*y, n, 2*n) >= 4 for y in points)]
            check(choices, "no preliminary diameter")
            for a in choices:
                kept = [y for y in points
                        if (2*((y-a) % n) < n) == (2*((-a) % n) < n)]
                reflected = [(2*a-y) % n for y in kept]
                check(all(dist(2*y, 0, n) >= 4
                          for y in kept[1:]+reflected), "bad antipode")
                count += 1
    print("PASS:", count, "preliminary reflection choices")


def exponents():
    total = 0
    for s in range(1, 24):
        for j in range(2*s):
            check(2*s-1-j+Q((j+1)//2, 2) >= Q(s, 2),
                  "isolated derivative exponent")
            total += 1
    for n in range(1, 12):
        for m in range(n+1, 28):
            for z in [Q(1), Q(3, 2), Q(4), Q(17, 16)]:
                check(z**n-1 <= Q(n, m)*(z**m-1), "second-norm clipping")
                total += 1
    print("PASS:", total, "derivative and clipping exponents")


if __name__ == "__main__":
    moments()
    cuts()
    isolated_points()
    exponents()
