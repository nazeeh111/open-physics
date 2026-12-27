"""Exact independent controls for the tail weight and unrestricted ceiling."""
import argparse
from collections import Counter
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from corner_moments import D as B
from fifth_moments import A, M, catalogue, product
from read_tiles import check, load_inputs


ONE = (1, 1)


def plus(a, b):
    return [x+y for x, y in zip(a, b, strict=True)]


def minus(a, b):
    return [x-y for x, y in zip(a, b, strict=True)]


def scale(t, row):
    return [t*x for x in row]


def mul(a, b):
    result = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i+j] += x*y
    return result


def edge(data, atoms, corners, lo, hi):
    p, q = (M+lo, M+hi), (M-lo, M-hi)
    common = product(p, p, q, q)
    pars = [v[-47:] for v in corners]
    f, l, k = (scale(A, mul(common, [v[i] for v in pars])) for i in (2, 3, 4))
    a = [0]*6
    g = [0]*6
    for j, name in enumerate(atoms):
        at = data[name]
        pivot = at["bounds"][0]
        c = at["coefficients"]
        w = [v[3*j+2] for v in corners]
        if pivot <= lo:
            r, s, h = p, q, M+pivot
        else:
            check(pivot >= hi or w == [0, 0], "interior active pivot")
            r, s, h = q, p, M-pivot
        a = plus(a, scale(c[13]*h, product(w, r, s, s, ONE)))
        g = plus(g, scale(c[20]*h*h, product(w, s, s, ONE, ONE)))
    return a, g, f, l, k


def coefficients(data, atoms, box, corners):
    left, right, lo, hi = box
    z = (lo, hi)
    rows = []
    for i in (0, 1):
        a, g, f, l, k = edge(data, atoms, corners[2*i:2*i+2], lo, hi)
        rows.append([scale(M, mul(ONE, g)),
                     minus(scale(M, mul(ONE, a)), mul(z, g)),
                     scale(M, mul(ONE, minus(f, g))),
                     minus(mul(z, minus(g, f)), scale(M, mul(ONE, a))),
                     scale(M, mul(ONE, l)),
                     scale(M, mul(ONE, k))])
    planes = []
    for j in range(6):
        l, r = (left, right) if j in (2, 3) else (M, M)
        planes.append([scale(l, rows[0][j]),
                       plus(scale(l, rows[1][j]), scale(r, rows[0][j])),
                       scale(r, rows[1][j])])
    return planes


def allowed(cell):
    g, a, b, c, l, k = cell
    return l > 0 and (abs(g)+abs(a)+abs(b)+abs(c))**2 <= l*k


def evaluate(plane, u, v):
    return sum(coef*(1-u)**(2-i)*u**i*(1-v)**(6-j)*v**j
               for i, row in enumerate(plane) for j, coef in enumerate(row))


def compare(data, atoms, box, corners, planes, u, v):
    """Evaluate the original rational formula without the homogeneous expansion."""
    left, right, lo, hi = box
    x = ((1-u)*left+u*right)/M
    z = ((1-v)*lo+v*hi)/M
    w = [(1-u)*(1-v), (1-u)*v, u*(1-v), u*v]

    def value(i):
        return sum(s*row[i] for s, row in zip(w, corners, strict=True))/B

    a = g = 0
    for j, name in enumerate(atoms):
        at = data[name]
        pivot = Fraction(at["bounds"][0], M)
        factor = min((1+pivot)/(1+z), (1-pivot)/(1-z))
        a += value(3*j+2)*at["coefficients"][13]*factor/A
        g += value(3*j+2)*at["coefficients"][20]*factor**2/A
    f, l, k = (value(i-47) for i in (2, 3, 4))
    original = [g, a-z*g, x*(f-g), x*(z*g-a-z*f), l, k]
    common = M**2*A*B*(M*(1+z))**2*(M*(1-z))**2
    check(allowed(original), "direct ceiling")
    check([evaluate(plane, u, v)/common for plane in planes] == original, "identity mismatch")


def tail(data, atoms, box, corners):
    """A second test with independent maxima of all three scalar quantities."""
    x, z = Fraction(box[1], M), Fraction(box[3], M)
    theta = max(Fraction(sum(data[t]["coefficients"][22]*row[3*j+2]
                             for j, t in enumerate(atoms)), A*B) for row in corners)
    beta = Fraction(max(row[-22] for row in corners), B)
    xi = Fraction(max(row[-23] for row in corners), B)
    check(min(theta, beta, xi) >= 0, "tail signs")
    return Fraction(3, 2)*(theta*(1+2*x/3+x*x)+Fraction(3, 2)*beta*(1+x)**2*(1+z)**2+x*x*xi)


def run(folder):
    data = catalogue(folder.parent)
    counts = Counter()
    maximum = Fraction()
    samples = [(Fraction(), Fraction()), (Fraction(1), Fraction(1)),
               (Fraction(2, 5), Fraction(4, 7))]
    for name, group in load_inputs(folder):
        if name[0] == "B":
            continue
        atoms = group["atoms"]
        for index, (box, corners) in enumerate(group["rectangles"], 1):
            if name[0] == "T":
                bound = tail(data, atoms, box, corners)
                check(bound <= Fraction(1, 5), "tail weight")
                maximum = max(bound, maximum)
                counts["T"] += 1
                continue
            planes = coefficients(data, atoms, box, corners)
            for i in range(3):
                for j in range(7):
                    cell = [p[i][j] for p in planes]
                    check(allowed(cell), f"{name} {index} {i} {j}")
                    counts["controls"] += 1
                    if counts["controls"] == 1:
                        g, a, b, c, l, k = cell
                        check(not allowed([g, a, b, c, 0, k]), "zero positive pivot")
                        check(not allowed([l*k+1, a, b, c, l, k]), "oversized mixed term")
            for u, v in samples:
                compare(data, atoms, box, corners, planes, u, v)
                counts["points"] += 1
            counts["U"] += 1
    check(counts == Counter(T=280, U=481, controls=10101, points=1443), "counts")
    print("Verified 280 tail weights by independent maxima, largest upper bound", maximum)
    print("Verified 10101 controls on 481 rectangles and 1443 exact point comparisons")
    print("Rejected zero pivot and oversized mixed term")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tiles", type=Path)
    run(parser.parse_args().tiles)
