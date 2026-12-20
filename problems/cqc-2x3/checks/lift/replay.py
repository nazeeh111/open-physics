"""Exact scalar and example checks for Complementary correlations near a pure marginal.

Python 3.10+. Only the standard library is needed. All tests use integers or
fractions, including the interval endpoints. Run without any input files.
"""
from fractions import Fraction as F
from math import comb, isqrt


def need(test, message):
    if not test:
        raise ArithmeticError(message)


def endpoint_polynomials():
    b = F(307, 1000)
    A = []
    for j in range(5):
        a = 2*(F(1, 2*j+1) - (b if j == 0 else 0))
        A.extend((a, -a*(b+F(1, 3))))
    A[0] -= 1
    B = [1-2*b, 1-3*b-F(1, 3), -b, F(2, 15), 0, F(2, 35)]
    for poly, n, minimum in [(A, 11, F(14312, 4640625)), (B, 5, F(53, 3500))]:
        coeff = [sum(p*F(comb(i, j), comb(n, j)) for j, p in enumerate(poly))
                 for i in range(n+1)]
        need(min(coeff) == minimum > 0, "Bernstein minimum")
        for j in range(n+1):
            exact = sum(coeff[i]*comb(n, i)*comb(n-i, j-i)*(-1)**(j-i)
                        for i in range(j+1))
            need(exact == (poly[j] if j < len(poly) else 0), "polynomial reconstruction")
        print("Degree", n, "minimum", minimum, "at", coeff.index(minimum))


def weighted_disk():
    g, r = F(79, 100), F(12, 25)

    def coefficient(j):
        return (1-g)/(2*j+1) + 2*g/(2*j-1) - g/(2*j-3)

    # Lower bounds on the constant, linear and quadratic coefficients after
    # replacing the terms of degrees 3 through 8 by tangents at r.
    C, B, A = (1-g)/3, coefficient(2), coefficient(3)
    for j in range(4, 10):
        a = coefficient(j)
        need(a > 0, "positive higher coefficient")
        B += a*(j-1)*r**(j-2)
        C -= a*(j-2)*r**(j-1)
    need(A*100000 >= 8266 and B*100000 >= -8609 and C*100000 >= 2258,
         "weighted tangent")
    need(8609**2 < 4*8266*2258, "discriminant")
    print("Weighted tangent and discriminant passed.")


SCALE = 10**36
N = 36


def down(x):
    return F(x*SCALE // 1, SCALE)


def up(x):
    return -down(-x)


def root(x):
    need(x >= 0, "real square root")
    r = isqrt(x*SCALE**2 // 1)
    need(r*r <= x*SCALE**2 < (r+1)**2, "integer square root")
    return F(r, SCALE), F(r+1, SCALE)


def log_unit(x):
    need(1 <= x <= 2, "range reduction")
    y = F(x-1, x+1)
    a = 2*sum(y**(2*j+1)/(2*j+1) for j in range(N))
    b = a + 2*y**(2*N+1)/((2*N+1)*(1-y*y))
    return down(a), up(b)


LN2 = log_unit(2)


def log_bounds(x):
    x = F(x)
    need(x > 0, "log at nonpositive value")
    k = 0
    while x > 2:
        x /= 2
        k += 1
    while x < 1:
        x *= 2
        k -= 1
    a, b = log_unit(x)
    c, d = (k*LN2[0], k*LN2[1])
    return a+min(c, d), b+max(c, d)


def lower(x):
    return log_bounds(x)[0]


def upper(x):
    return log_bounds(x)[1]


def scalars():
    need(F(".693") < LN2[0] <= LN2[1] < F(".694"), "log 2")
    need(upper(4+2*root(F(2))[1]) < F("1.93"), "residual")
    need(F(".21")*F("1.93") < F(".41"), "residual rate")
    # H(1/sqrt(2)) is the sum of 2^-j/(2j+1).
    a = sum(F(1, 2**j*(2*j+1)) for j in range(16))
    need(2*(a+F(2, 2**16*33)) < F("2.5"), "weaker axis")
    need(upper(F(7, 2))+F(".525") < lower(6), "large ratio")
    need(F("1.336") < 1-upper(F(5, 7)) <= 1-lower(F(5, 7)) < F("1.337"),
         "constant term")
    need(1 < lower(F(7, 2)) and F(2, 7)*upper(F(7, 2)) < F(".358"),
         "monotonicity and linear term")
    need(-F("1.336")+F(".358")+F(".41") < -F(".56"), "linear coefficient")
    need(lower(F(1, 4)) > -F("1.56")
         and F("1.537")+F(1, 4) < lower(6), "small ratio")
    # Reference switch for e=0.
    need(1-2*F(1, 20)/(1-F(".3")/20) > F(".89"), "small q radius")
    need(lower(F(7, 3))-1+F(".306")*F(".89")+F(".89")**2/6-F(3, 14)
         > F(".037"), "small q margin")
    need(F(".3")/(1+root(F(".7"))[0])**2 < F(".089"), "overlap")
    need(lower(F(10, 3)) > F("1.203") and upper(10) < F("2.303"), "rank-two logs")
    need(F("1.203")-1-F(".075")-F(".15")**2/(6*F(".85")) > F(".123"),
         "entropy intercept")
    for r in [F(0), F(".9")]:
        need(F(".0445")*(1+r)*(F("2.694")-lower(1-r)) <
             F(".123")+F(".381")*r, "rank-two comparison")
    print("Reference choice and dimension-independent constants passed.")


# s, e/d, largest t, lower bound on 1000 G/d, lower bound on 10^9 G_2.
ROWS = [
    (F(3, 10), F(0), F(0), 0, 371250915),
    (F(1, 5), F(1, 20), F(1, 16), 38, 257285184),
    (F(1, 6), F(3, 20), F(9, 50), 17, 198642051),
    (F(1, 10), F(2, 5), F(4, 9), 66, 94926421),
    (F(1, 50), F(4, 5), F(40, 49), 20, 9035393),
]


def thresholds():
    for s, w, t, claimed, _ in ROWS[1:]:
        need(t == w/(1-s) and 0 < t < 1, "projection cutoff")
        a = lower((1-s)/s)
        need(upper(t)+F("1.59") < a, "decreasing in t")
        y = (1-t)*(a-1)+t*lower(t)-F(".41")*t-s/(2*(1-s))
        need(y*1000 > claimed > 0, "corner")
        print("s", s, "e/d", w, "lower bound on 10^8 G/d", y*10**8 // 1)


def exact(x):
    return F(x), F(x)


def law_entropy(law):
    """Natural entropy interval from rational probability intervals."""
    lo = hi = F(0)
    need(sum(a for a, b in law) <= 1 <= sum(b for a, b in law), "mass")
    for a, b in law:
        if a == b == 0:
            continue
        need(0 < a <= b <= 1, "positive probability or exact zero")
        lo -= a*upper(b)
        hi -= b*lower(a)
    return lo, hi


def sum_boxes(boxes):
    return sum(a for a, b in boxes), sum(b for a, b in boxes)


def information(table):
    flat = [c for row in table for c in row]
    x, y = sum_boxes([law_entropy([sum_boxes(row) for row in table]),
                      law_entropy([sum_boxes(col) for col in zip(*table)])])
    a, b = law_entropy(flat)
    return x-b, y-a


def examples():
    need(law_entropy([exact(1), exact(0)]) == (0, 0), "zero eigenvalue")
    for s, w, _, _, value in ROWS:
        q = F(1, 4)
        d = s*q
        e = w*d
        u, v = 3*e/2, d-e
        a, b = 1-q-u/2, q-u/2-v
        need(a > 0 and b > 0 and v >= 0 and u >= 0, "positive state")
        joint = [a+v+u/6, b+u/6] + [u/6]*4
        bob = [1-d, v+u/3, u/3]
        alice = [a+u/2, b+v+u/2]
        for p in [joint, bob, alice]:
            need(sum(p) == 1 and min(p) >= 0, "normalized spectrum")
        need(1-max(bob) == d and min(alice) == q, "marginal parameters")
        need(sum(sorted(joint)[:4]) == e, "tail")
        zz = [[exact(c/10+u/6) for c in row]
              for row in [[9*a+b, v, F(0)], [a+9*b, 9*v, F(0)]]]
        yy = []
        for sign in [1, -1]:
            row = []
            for cos in [F(1), F(-1, 2), F(-1, 2)]:
                ends = [(F(1, 2) + sign*(F(3, 20)+F(4, 5)*r*cos))/3
                        for r in root(a*v)]
                row.append((min(ends), max(ends)))
            yy.append(row)
        for tab, axis in [(zz, F(2, 5)), (yy, F(3, 10))]:
            for row, sig in zip(tab, [1, -1]):
                lo, hi = sum_boxes(row)
                need(lo <= (1+sig*axis)/2 <= hi, "measured Alice law")
        lo, hi = sum_boxes([law_entropy(list(map(exact, p))) for p in [alice, bob]])
        r, t = sum_boxes([law_entropy(list(map(exact, joint))),
                          information(zz), information(yy)])
        need(0 < value*LN2[1] < 10**9*(lo-t) <= 10**9*(hi-r)
             < (value+1)*LN2[0], "gap interval")
        print("Rank", sum(t > 0 for t in joint), "d", d, "e", e,
              "10^9 times gap in bits strictly between", value, "and", value+1)


def main():
    endpoint_polynomials()
    weighted_disk()
    scalars()
    thresholds()
    examples()
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
