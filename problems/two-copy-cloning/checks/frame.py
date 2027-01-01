"""Verify the obstruction to a common quadratic bound in ROUTES.md.

No solver is involved. Use unnormalized directions and weight their
outer products to sum to I. Evaluate the two record payoffs as matrices.
"""
from fractions import Fraction
from itertools import product
from pathlib import Path
from runpy import run_path

field = run_path(str(Path(__file__).with_name("readouts.py")))
s, F, require = (field[k] for k in ("S", "Field", "require"))
t = 2*s.inverse()
d = 8*(s-1).inverse()
idx = range(4)


def dot(u, v):
    return sum(x*y for x, y in zip(u, v, strict=True))


def value(u, sign):
    # sqrt(2) f_j and A/sqrt(2), so all products are in Q(s).
    f = (1, 0, sign, 0)
    a = (1, 0, 0, 0)
    z = [[2*x*(i == j)+d*(f[i]*a[j]+a[i]*f[j])/2
          for j in idx] for i, x in enumerate([1, 1, t, 0])]
    m = [[s*(i == j)-d*f[i]*f[j]/2 for j in idx] for i in idx]
    numerator = dot(u, [dot(r, u) for r in z])
    denominator = dot(u, [dot(r, u) for r in m])
    require(denominator.sign() > 0, "bad denominator")
    return numerator*numerator/denominator


def main():
    e = [(1, 1, 0, 0), (1, -1, 0, 0), (0, 0, -1, 1), (0, 0, 1, 1)]
    f = [(0, -1, 0, 1), (0, 1, 0, 1), (1, 0, 1, 0), (1, 0, -1, 0)]
    for i, j in product(idx, repeat=2):
        require(dot(e[i], e[j]) == dot(f[i], f[j]) == 2*(i == j), "bases")
        require(dot(e[i], f[j]) == 1-2*(i == j), "cross signs")
    k = Fraction(101, 5101)
    h = k/(k+Fraction(40, 41))
    frame = [((0, 1, 0, 0), 1, Fraction(1)), ((0, 0, 0, 1), 1, Fraction(1))]
    for sign in (1, -1):
        frame.extend([((1, 0, 9*sign, 0), sign, h/82),
                      ((51, 0, 50*sign, 0), sign, (1-h)/5101)])
    for i, j in product(idx, repeat=2):
        require(sum(w*u[i]*u[j] for u, _, w in frame) == (i == j), "identity")
    require(all(w > 0 for _, _, w in frame), "positive weights")
    charge = s*(2+t*t)-2*d
    total = sum(value(u, sign)*F(w.numerator, 0, 0, w.denominator)
                for u, sign, w in frame)
    require((total-charge-F(472, 0, 0, 10**6)).sign() > 0, "margin")
    print("Both bases, all 16 signs and the resolution of I passed.")
    print("Frame sum minus trace budget exceeds 472/10^6.")
    print("This excludes the common quadratic bound. The frame is not a strategy.")


if __name__ == "__main__":
    main()
