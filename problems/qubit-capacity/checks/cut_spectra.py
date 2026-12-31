"""Exact sign checks for the single-site comparison. Standard Python."""
from fractions import Fraction as F


def log_bounds(x):
    """Enclose ln(x) by 64 rational terms and a geometric tail."""
    assert x >= 1
    z = (x - 1)/(x + 1)
    lo = 2*sum(z**i/i for i in range(1, 129, 2))
    return lo, lo + 2*z**129/(129*(1-z*z))


def curve(t, w):
    """Enclose C and its first w-derivative. Both depend affinely on ln(1/r)."""
    a, b = (1+t)/2, (1-t)/2
    r = b*b*(1-w)/(a*t*w)
    assert 0 < r < 1
    values, slopes = [], []
    for h in log_bounds(1/r):
        numerator = 1-r*r-2*r*h
        j = numerator/(1-r)**3
        jp = (2*(1-r-h)*(1-r)+3*numerator)/(1-r)**4
        values.append(2*b + t*w - t*t*j/a)
        slopes.append(t + t*b*b*jp/(a*a*w*w))
    return min(values), max(values), min(slopes), max(slopes)


def slope_bracket(t, left, coefficient):
    l = F(left, 10**6)
    r = l + F(2, 10**6)
    p = r + F(1, 10**6)
    lo = curve(t, l)
    hi = curve(t, r)
    plus = curve(t, p)
    assert lo[3] < 0 < hi[2] <= hi[3] < plus[2]
    assert coefficient < hi[0] - hi[3]*(r-l)
    assert coefficient < 1 - 2*t*t/(1+t)
    print(f"t = {t}, bracket ({l},{r}), lower bound {coefficient}")


def classical(t):
    """Bounds for the sharp quantum-side-information coefficient."""
    a = (1+t)/2
    h0, h1 = log_bounds((1+t)/(1-t))
    return tuple(2*t**3/(a*(1-t*t)*h) for h in (h1,h0))


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    target = 1 - 4*F(4873, 20000)/3
    slope_bracket(F("0.7216644"), 162179, F("0.000000119"))
    slope_bracket(F("0.721664"), 162179, F("0.00000115"))
    slope_bracket(target, 167672, F("0.11562958"))
    assert 3*(1-F("0.7216644"))/4 == F("0.2087517")
    assert classical(F("0.72166468753609"))[1] < 1
    assert classical(F("0.72166468753610"))[0] > 1
    r0, r1 = classical(target)
    assert F("0.82322610137") < r0 <= r1 < F("0.82322610138")
    t = F(29,40)
    assert (2*t/(1+t))**2 < 1/(1+t*t/(3*(1-t*t)))
    print("Classical coefficient in (0.82322610137, 0.82322610138)")
    print("Classical endpoint in (0.72166468753609, 0.72166468753610)")


if __name__ == "__main__":
    main()
