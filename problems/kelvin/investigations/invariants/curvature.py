"""Curvature of the heavy-label score. Uses only the standard library."""
from fractions import Fraction as F
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("Leave assertions enabled")

library = runpy.run_path(str(Path(__file__).resolve().parents[2]/"investigations/offsets/check.py"))
globals().update({k: library[k] for k in ("normal", "power", "neglog", "U", "ROOT")})


def curvature():
    # Tails outside [-8,8] add at most 10^-8. The truncation estimate
    # uses phi(8)<6e-15, s>=1e-3, Phi(-x)<=exp(-x^2/2).
    n = 200
    assert normal(F(8))[3]*10**15 < 6*U
    assert 4*F(6, 10**15)**2*10**9/16+F(6, 10**15)/8 < F(1, 10**8)
    # 4/e^2 < .55.
    assert F(4, 1) < F(55, 100)*F(27, 10)**2
    data = []
    for i in range(-8*n, 8*n):
        lo, hi, _, _ = normal(F(i, n))
        data.append((neglog(hi)[0], neglog(lo)[1]))
    floor = F(34, 25)
    best = 1000
    top = 1000
    for i in range(1, 3*n+1):
        s = normal(-F(i, n))[0]
        assert 1000*s >= U
        # Upper sum at s, using a rectangle at each left endpoint.
        hi = F(sum(b*b*power(a, s, True) for a, b in data), s**3*n)
        hi += F(11*U, 10*n*s)+F(1, 10**8)
        J = normal(F(i-1, n))[3]
        low = F(ROOT, J)-hi
        best = min(best, low)
        if 10*i <= n:
            top = min(top, low)
        assert low >= floor, (i, float(low))
    # s below Phi(-3) uses the uniform moment estimate in offsets.tex.
    assert ROOT*5-7*U > 5*floor*normal(F(3))[3]
    # s <= 1/2 uses the value there as a lower bound for -F''(s).
    s = U//2
    left = F(sum(a*a*power(b, s, False) for a, b in data), s**3*n)
    left -= F(11*U, 10*n*s)
    assert left >= floor
    print("lower curvature on light branch x10^6 down", left*10**6//1)
    print("lower curvature on heavy branch grid x10^6 down", best*10**6//1)
    assert normal(F(1, 10))[0]*1000 > 531*U
    assert top > floor+F(1, 50)
    print("lower curvature up to Phi(.1) x10^6 down", top*10**6//1)
    print("uniform lower curvature", floor)


if __name__ == "__main__":
    curvature()
