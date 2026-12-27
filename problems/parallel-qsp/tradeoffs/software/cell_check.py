"""Rational checks for the nonsymmetric four-site construction.

All enclosures are outward rounded. Use the ten-term half-angle
calculation in the manuscript, independent of any numerical continuation.
"""
from fractions import Fraction as Q
from check import insist
from rate_check import Interval as I


def log10terms(x):
    insist(x.a > 0, "positive argument")
    t = (x-1)/(x+1)
    u = max(abs(t.a), abs(t.b))
    insist(u < 1, "log convergence")
    rem = 2*u**21/(21*(1-u*u))
    z, answer = t, I(0)
    for j in range(10):
        answer = answer+2*z/(2*j+1)
        z = z*t*t
    return answer+I(-rem, rem)


def check():
    s = I("1.414213562373095", "1.414213562373096")
    insist(s.a**2 < 2 < s.b**2, "radical bracket")
    a = 4*s-5
    b = (a-1)/2

    def half(x):
        return ((1-x)/2).root(), ((1+x)/2).root()
    sa, ca = half(a)
    sb, cb = half(b)
    logs, ders = [], []
    for st, ct, sign in [(sa, ca, 1), (I(1), I(0), -1), (-sa, ca, 1)]:
        # B+t in (0,2 pi), sign of sin((B-t)/2) given explicitly.
        logs.append(log10terms((st if st.a >= 0 else -st)/(sb*ct+cb*st)))
        ders.append((sign*(cb*ct+sb*st))/(2*sign*(sb*ct-cb*st)))
    for vec, ref in [(logs, [-844, 441, -37]), (ders, [1050, -595, 140])]:
        for z, target in zip(vec, ref):
            insist(target-2 < 1000*z.a <= 1000*z.b < target+2, "cell entry")
    x, y, z = logs
    f, g, h = ders
    det = (y-x)*(h-f)-(z-x)*(g-f)
    print("Four-site cofactor", det.a, det.b)
    insist(Q("0.156765") < det.a <= det.b < Q("0.156770"), "cell determinant")


def cubic_witness():
    rows = [[Q(x, d) for x in r] for d, r in (
        (26, [-23, 1, 22]), (182, [-179, 61, 118]), (134, [-109, -13, 122]))]
    initial = Q(1)
    levels = set()
    for a, b, c in rows:
        levels.add(4*a**3-3*a)
        insist(a < b < c and a+b+c == 0 and a*b+b*c+c*a == -Q(3, 4), "Chebyshev preimage")
        initial *= (1+abs(4*a**3-3*a))/4
    insist(initial > Q(".04160") and len(levels) == 3 and max(map(abs, levels)) < 1,
           "initial cubic product")
    upper = Q(1)
    for i, j, l, bound in [(0, 0, 2, ".29213"), (1, 2, 0, ".33477"), (2, 1, 1, ".42397")]:
        a, b, c = rows[i][0], rows[j][1], rows[l][2]
        s, p = a+b+c, a*b+b*c+c*a
        r = I(s*s-3*p).root()
        for t in [I(-1), I(1), (r+s)/3, (s-r)/3]:
            v = (t-a)*(t-b)*(t-c)
            insist(-Q(bound) < v.a <= v.b < Q(bound), "new cubic norm")
        upper *= Q(bound)
    insist(upper < Q(".04147"), "improved cubic product")
    print("Cubic product", initial, "to at most", upper)


if __name__ == "__main__":
    check()
    cubic_witness()
