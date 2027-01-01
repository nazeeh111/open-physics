"""Certify the two preparation signals, tables, spectra and gaps by rational arithmetic.

All decimals in the input are exact. Only the reported enclosures use
truncation. An eigenvalue known to vanish is omitted from the entropy.
"""
from fractions import Fraction as F
from itertools import permutations
from math import isqrt, prod

UNIT = 10**24


def check(condition, message):
    if not condition:
        raise ValueError(message)


def rounded(lo, hi):
    check(lo <= hi, "interval endpoints")
    return F(lo*UNIT//1, UNIT), F(-((-hi*UNIT)//1), UNIT)


def root(v):
    check(v >= 0, "negative radicand")
    j = isqrt(v.numerator * UNIT**2 // v.denominator)
    a = F(j, UNIT)
    b = a if a*a == v else F(j+1, UNIT)
    check(0 <= a <= b and a*a <= v <= b*b, "square root")
    return a, b


def reduced(y):
    """Natural logarithm by the odd series on [1,2]."""
    check(F(1) <= y <= 2, "reduced logarithm")
    v = (y-1)/(y+1)
    n = 24
    lo = sum(2*v**j/j for j in range(1, 2*n, 2))
    tail = 2*v**(2*n+1)/((2*n+1)*(1-v*v))
    return rounded(lo, lo+tail)


LN2 = reduced(F(2))


def neglog(x):
    check(0 < x <= 1, "probability")
    n = 0
    while x < 1:
        x *= 2
        n += 1
    lo, hi = reduced(x)
    return rounded(n-hi/LN2[0], n-lo/LN2[1])


def entropy(weights):
    a = b = F(0)
    for lo, hi in weights:
        if lo == hi == 0:
            continue
        check(0 < lo <= hi <= 1, "positive eigenvalue")
        a += lo*neglog(hi)[0]
        b += hi*neglog(lo)[1]
    return rounded(a, b)


def singleton(x):
    return x, x


def bit(c):
    """Binary entropy at probabilities (1±c)/2."""
    lo, hi = c
    return entropy([((1+lo)/2, (1+hi)/2), ((1-hi)/2, (1-lo)/2)])


def subtract(a, *rest):
    return rounded(a[0]-sum(r[1] for r in rest), a[1]-sum(r[0] for r in rest))


def add(*parts):
    return rounded(sum(x[0] for x in parts), sum(x[1] for x in parts))


def determinant(matrix):
    n = len(matrix)
    out = F(0)
    for indices in permutations(range(n)):
        parity = sum(i > j for k, i in enumerate(indices) for j in indices[k+1:])
        out += (-1)**parity*prod(matrix[i][j] for i, j in enumerate(indices))
    return out


def positive_spectrum(matrix):
    """Four distinct sign changes isolate all roots of a quartic."""
    def value(x):
        return determinant([[x*(i == j)-v for j, v in enumerate(row)]
                            for i, row in enumerate(matrix)])

    check(len(matrix) == 4 and all(len(row) == 4 for row in matrix), "quartic")
    check(sum(matrix[i][i] for i in range(4)) == 1, "trace")
    result = []
    for endpoint in (20, 98, 317, 563):
        a, b = F(endpoint, 1000), F(endpoint+1, 1000)
        left = value(a)
        check(left*value(b) < 0, "sign change on printed interval")
        for _ in range(85):
            mid = (a+b)/2
            f = value(mid)
            if f == 0:
                a = b = mid
                break
            if f*left > 0:
                a = mid
            else:
                b = mid
        check(value(a)*value(b) <= 0, "lost sign change")
        result.append(rounded(a, b))
    check(len(result) == 4 and result[0][0] > 0 and result[-1][1] < 1 and
          all(a[1] < b[0] for a, b in zip(result, result[1:])), "four positive roots")
    return result


def report(name, interval, digits=12):
    lo, hi = interval
    scale = 10**digits
    left, right = lo*scale//1, -((-hi*scale)//1)
    check(0 <= left <= right <= scale and right-left <= 1, name)
    print(f"{name:26s}  [{left//scale}.{left%scale:0{digits}d}, "
          f"{right//scale}.{right%scale:0{digits}d}]")


def table(a, b, weights, matrix, denominator):
    cells = [[sum(p*(1+sign*m)/4 for p, m in zip(outcomes, (a, b)))
              for outcomes in zip(*weights)] for sign in (1, -1)]
    check(cells == [[F(z, denominator) for z in row] for row in matrix], "observed table")
    check(sum(map(sum, cells)) == 1 and all(x > 0 for row in cells for x in row), "table support")
    m = sum(cells[0])-sum(cells[1])
    v = sum((p-q)**2/(p+q) for p, q in zip(*cells))-m*m
    check(m == (a+b)/2 and v == F(2, 25), "moments")
    rows = entropy([singleton(sum(row)) for row in cells])
    cols = entropy([singleton(p+q) for p, q in zip(*cells)])
    both = entropy([singleton(t) for row in cells for t in row])
    return subtract(add(rows, cols), both)


def verify():
    x, z, t = F(1, 25), F(7, 20), F(2, 5)
    xa, xb, za, zb = x+t, x-t, z+t, z-t
    u, v = 1-xa*xa-za*za, 1-xb*xb-zb*zb
    check((u, v) == (F(2439, 10000), F(8679, 10000)), "Bloch radii")
    # For both signals, eigenvalues of (I+r·σ)/2 are (1±|r|)/2.
    # The real center has two positive eigenvalues per signal. At
    # the two ends the omitted eigenvalue of each signal is exactly 0.
    check(0 < u < 1 and 0 < v < 1, "qubit positivity")
    d = root(F(1, 3))
    check(0 < d[0] <= d[1] < 1, "independent Bob rays")
    direct = [F(1), F(0), F(0)]
    uniform = [F(1, 3)]*3
    iq = table(za, zb, [direct, uniform], [[124, 19, 19], [36, 21, 21]], 240)
    ir = table(xa, xb, [uniform, direct], [[42, 18, 18], [58, 7, 7]], 150)
    def printed(interval, left):
        """Certify the digits in the article, including trailing zeros."""
        unit = F(1, 10**len(left.split(".")[1]))
        check(F(left) <= interval[0] <= interval[1] < F(left)+unit, left)

    printed(iq, "0.06420894")
    printed(ir, "0.05939266")
    report("I_Q", iq)
    report("I_R", ir)
    # Matrix of the joint state on the four-dimensional support,
    # using the two unnormalized label vectors of the block reduction.
    a = [[(1+za)/4, xa/4], [xa/4, (1-za)/4]]
    b = [[(1+zb)/4, xb/4], [xb/4, (1-zb)/4]]
    real = [row+row for row in a]+[[x/3 for x in row]+row for row in b]
    spec = positive_spectrum(real)
    for i, val in enumerate(spec):
        report("center eigenvalue "+str(i+1), val)
    sb = bit(d)
    middle = subtract(add(bit(root(x*x+z*z)), sb), entropy(spec))
    smallest = subtract(middle, iq, ir)
    printed(middle, "0.214535915803")
    printed(smallest, "0.090934303175")
    report("center I_AB", middle)
    report("minimum G", smallest)
    dots = root(u*v)
    ends = []
    for sign, label in [(1, "same"), (-1, "opposite")]:
        dot = [(1+xa*xb+za*zb+sign*y)/2 for y in dots]
        c = root(min(dot))[0], root(max(dot))[1]
        check(0 < c[0] <= c[1] < 1, "qubit overlap")
        cd = c[0]*d[0], c[1]*d[1]
        raw = subtract(add(bit(c), sb), bit(cd))
        gap = subtract(raw, iq, ir)
        printed(raw, "0.378642431609" if sign == 1 else "0.657867688801")
        printed(gap, "0.255040818981" if sign == 1 else "0.534266076173")
        report(label+" overlap", c)
        report(label+" I_AB", raw)
        report(label+" G", gap)
        ends.append(gap)
    check(0 < iq[0] and 0 < ir[0], "both tables are informative")
    check(0 < smallest[0] <= smallest[1] < ends[0][0] and
          ends[0][1] < ends[1][0] and ends[1][1] < 1, "gap order")
    check(ends[1][0]-ends[0][1] > F(27, 100), "rank-two separation")
    contrast = subtract(ends[1], ends[0])
    printed(contrast, "0.279225257")
    check(contrast[0] > F("0.279225257"), "strict lower bound")
    report("difference", contrast)
    print("Trace, support ranks, both tables, four roots and gap order certified.")


if __name__ == "__main__":
    verify()
