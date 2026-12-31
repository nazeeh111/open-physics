"""Rational brackets for the orientation argument. Standard Python."""
from fractions import Fraction as F
from math import comb


def orientation():
    """Upper bounds in the orientation table, including all j."""
    def cubic(t):
        return t**3 + 3*t**2 - t - 1
    lo, hi = F(67513, 100000), F(67514, 100000)
    assert cubic(lo) < 0 < cubic(hi)
    p, r = (1 + hi)/2, (1 - hi)/2
    c = hi/p
    for k, d, w in [(2, F(14, 25), [F(i, 100) for i in (13, 37, 13)]),
                    (3, F(11, 20), [F(i, 200) for i in (7, 31, 31, 7)])]:
        assert w == w[::-1] and sum(comb(k, i)*x for i, x in enumerate(w)) == 1
        assert 0 < d < 2*lo/(1 + lo) < c < 1
        g = 1 + (d-c)**2/(1-c*c)
        upper = []
        for j in range(k+1):
            v = (hi**2/(p*r))**k * (p*d**2/r)**j * sum(
                comb(k-j, i) * w[i]**2 * (g*(1-lo)/(1+lo))**i
                for i in range(k-j+1))
            assert 0 < v < F(19, 20)
            upper.append(v)
        print("k =", k, "maximum rational bound (rounded):", float(max(upper)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    orientation()
