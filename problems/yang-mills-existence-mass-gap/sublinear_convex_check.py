"""Exact checks of the weighted Hessian and penalty signs."""
from fractions import Fraction as Q
from itertools import product


def test_weight(n):
    B = n*n
    ratio = 1+Q(1, n)
    # H = I + B [[1,-1],[-1,1]], D=diag(1,ratio).
    # Smaller eigenvalue of the symmetric conjugation is exact here.
    def lower(r):
        return 1+B-B*(r+1/r)/2
    assert lower(ratio) == 1-Q(1, 2)/ratio
    assert lower(ratio) >= Q(1, 2)
    assert lower(1+Q(2, n)) < 0


def test_penalty(n, j, z):
    r = Q(1, n)
    x = z*r
    # Local residual L = 1+j*x, R=L−x²/2.
    # L≥3r² so the softened hinge equals L−(5/2)r².
    L = 1+j*x
    R = L-x*x/2
    hinge = L-Q(5, 2)*r*r
    assert L >= 3*r*r and hinge > 0
    core = (j-x)**2-R
    # Hessian of 2*hinge*x², including the mixed term.
    correction = 4*hinge+8*x*j
    assert core+correction > 0
    assert correction != 4*hinge or x*j == 0
    return core < 0


if __name__ == "__main__":
    weights = penalties = negative = 0
    for n in range(3, 203):
        test_weight(n)
        weights += 1
    for args in product(range(16, 44), (Q(-1, 2), Q(1, 4), Q(1)), (Q(-1), Q(0), Q(1))):
        negative += test_penalty(*args)
        penalties += 1
    assert negative > 0
    print(weights, "weighted Hessians and excessive contrast failures,",
          penalties, "penalties,", negative, "negative unmodified curvatures")
