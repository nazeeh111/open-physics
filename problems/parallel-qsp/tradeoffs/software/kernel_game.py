"""Prove bounds on the cap-three transition by integer interval arithmetic.

Use a finite certificate with two nonnegative rational lists. No optimization,
floating-point value or assumed physical root enters the check. Run with -BSO.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
import json
from math import factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
UNIT = 10**23
MASS = (Q("2.543476"), Q("2.543494"))
SHIFT = (Q("-0.402867"), Q("-0.402863"))


def require(test, message):
    if not test:
        raise ValueError(message)


def pi_enclosure():
    def atan(d):
        f = sum(Q((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(22))
        return f, f+Q(1, 45*d**45)
    a, b = atan(5)
    c, d = atan(239)
    return int(UNIT*(16*a-4*d)), int(UNIT*(16*b-4*c))+1


PI_LO, PI_HI = pi_enclosure()


def sine(j, n):
    """Integer bounds, in units of 1/UNIT, for sin(pi*j/(6*n))."""
    j %= 12*n
    neg = j > 6*n
    if neg:
        j -= 6*n
    j = min(j, 6*n-j)
    x = Q(PI_LO*j//(6*n), UNIT)
    y = Q(PI_HI*j, 6*n*UNIT)
    # Alternation at x, then the Lipschitz bound for the true argument.
    a = sum((-1)**k*x**(2*k+1)/factorial(2*k+1) for k in range(16))
    b = a + x**33/factorial(33) + (y-x)
    lo, hi = max(0, int(a*UNIT)), min(UNIT, int(b*UNIT)+1)
    return (-hi, -lo) if neg else (lo, hi)


def ceiling(a, b):
    return -((-a)//b)


def powers(xlo, xhi):
    """Enclose r^(p+1)/(p*(p+1)) for r=2*x and p=3,9,15,..."""
    r, R = 2*xlo, 2*xhi
    require(0 <= r <= R < UNIT, "radius")
    lo, hi = r**4//UNIT**3, ceiling(R**4, UNIT**3)
    step, STEP = r**6//UNIT**5, ceiling(R**6, UNIT**5)
    require(STEP < UNIT, "tail ratio")
    rows, p = [], 3
    while True:
        # Includes the first omitted term and majorizes the geometric tail.
        tail = ceiling(UNIT*hi, p*(p+1)*(UNIT-STEP))
        if tail <= 10000:
            return rows, tail
        rows.append((p, lo//(p*(p+1)), ceiling(hi, p*(p+1))))
        lo, hi = lo*step//UNIT, ceiling(hi*STEP, UNIT)
        p += 6


def certify(data):
    require(type(data) is dict and set(data) == {"order", "den", "lower", "upper"},
            "certificate fields")
    n, den = data["order"], data["den"]
    upper, lower = data["upper"], data["lower"]
    require(type(n) is int and 2 <= n <= 512 and type(den) is int and den > 0, "sizes")
    for row in (upper, lower):
        require(type(row) is list and len(row) == n and
                all(type(x) is int and x >= 0 for x in row) and sum(row) > 0, "weights")

    tab = [sine(i, n) for i in range(12*n)]
    grid = list(range(1, n+1))
    # c_i and b_i are the left and middle knots at u_i. All indices start at 1.
    c = [None]+[tab[n-i] for i in grid]
    b = [None]+[tab[n+i] for i in grid]
    limits = [tab[3*i] for i in grid]
    rows = [0]*n
    cols = [0]*n
    for j in grid:
        series, tail = powers(*c[j])
        for i in grid:
            lo, hi = -tail, tail
            for p, a, A in series:
                s, S = tab[(p*i) % (12*n)]
                lo += (a if s >= 0 else A)*s//UNIT
                hi += ceiling((A if S >= 0 else a)*S, UNIT)
            # The sine series is nonnegative by its integral formula.
            require(hi >= 0, "sine sums")
            kl = 3*UNIT*max(0, lo)//PI_HI
            kh = ceiling(3*UNIT*hi, PI_LO)
            lower_entry = (2*(b[i][0]-c[i][1])//3 + kl -
                           max(0, c[j][1]-c[i][0]))
            upper_entry = (ceiling(2*(b[i][1]-c[i][0]), 3) + kh -
                           max(0, c[j][0]-c[i][1]))
            require(lower_entry <= upper_entry, "entry order")
            rows[i-1] += lower_entry*upper[j-1]
            cols[j-1] += upper_entry*lower[i-1]

    # Adapt to the actual residuals. Scaling either witness is immaterial.
    require(min(rows) > 0 and max(cols) > 0, "nonzero tests")
    lower_mass = Q(sum(y*s for y, (s, _) in zip(lower, limits)), max(cols))
    upper_mass = max(Q(sum(upper)*t, r) for r, (_, t) in zip(rows, limits))
    # Between grid points G is concave in u. The ratio for the sine is
    # at most h/sin(h), h = pi/(2*n).
    upper_mass *= Q(PI_HI, 2*n*tab[3][0])
    require(MASS[0] < lower_mass <= upper_mass < MASS[1], "mass bracket")

    def bound(d):
        x = 1 + 2*d
        require(0 < x < 1, "exponential argument")
        s = sum(x**k/factorial(k) for k in range(16))
        return s, s+2*x**16/factorial(16)

    require(2*PI_HI*bound(SHIFT[0])[1] < 3*UNIT*MASS[0] and
            2*PI_LO*bound(SHIFT[1])[0] > 3*UNIT*MASS[1], "shift bracket")
    return lower_mass, upper_mass


def read(path):
    def pairs(items):
        result = dict(items)
        require(len(result) == len(items), "repeated field")
        return result
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=pairs)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("certificate", nargs="?", type=Path,
                   default=HERE.parent/"counts"/"threshold.json")
    data = read(p.parse_args().certificate)
    a, b = certify(data)
    print("Order", data["order"], "rational lower", a, "rational upper", b)
    print("Certified 2.543476 < mass < 2.543494 and -0.402867 < shift < -0.402863")


if __name__ == "__main__":
    main()
