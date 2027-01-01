"""Integer/rational checks for Crossing zero in quantum reverse hypercontractivity."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Assertions are required for this calculation.")

t = F(10127, 15000)
a = (1 + t) / 2
b = 1 - a
r = t/a
p, q = -F(1, 12), F(1, 8)
assert r == F(20254, 25127) < (1-q)/(1-p) == F(21, 26)
assert t == 1 - F(4, 3) * F(4873, 20000)


def verify_spectrum(k, tau, determinant, large_diagonal, ell, h):
    # lambda_max >= large_diagonal and lambda_min >= determinant / trace.
    assert 2*large_diagonal >= tau > 0
    assert tau**2 >= 4*determinant > 0
    assert 0 < ell**k * tau < determinant
    assert 0 < h**k < large_diagonal
    return (ell+h)**k


def spectral_counterexample():
    # M_1 is an effect with determinant 1/2. Inverting M_r has
    # diagonal 12/(9-r^2) and off-diagonal -4r/(9-r^2).
    assert 0 < r < 1
    d = 9-r*r
    assert (12/d)**2 - (4*r/d)**2 == 16/d
    lo = verify_spectrum(8, 3*(a**8+b**8)/4, (a*b)**8/2, 3*a**8/4,
                         F("0.15440"), F("0.80798"))
    hi = 1/verify_spectrum(12, 12*(a**12+b**12)/d, 16*(a*b)**12/d,
                           12*a**12/d, F("0.16637"), F("0.86326"))
    assert hi < F(".705") < F(".735") < lo
    print(f"Output < {float(hi):.12f} and input > {float(lo):.12f} (rounded bounds)")


def factorization():
    # Evaluate both maps on matrix units Y, with output row k and column l.
    for i, j, k, l in product(range(2), repeat=4):
        y, tr = (i, j) == (k, l), i == j
        s = a*y + b*tr*(k == l == 1)
        assert r*s + (1-r)*tr*(k == l)*(a, b)[k] == t*y + b*tr*(k == l)


def physical_effect():
    # Input (3,-1)/sqrt(10), state Y produced by the first stage.
    y00, y01, y11 = a*F(9, 10), -3*a/10, a/10+b
    assert y00*y11-y01**2 == 9*a*b/10 and y00+y11 == 1
    score = F(3, 4)+y01*r/2
    assert score == F("0.64873")
    x, h, z = a**12*y00, (a*b)**6*y01, b**12*y11
    assert x*z-h*h == 9*(a*b)**13/10
    lo = verify_spectrum(13, x+z, x*z-h*h, x, F(".162"), F(".830"))
    assert lo * F(".735") > F(".66") > score
    c = lambda k: b*((a/b)**k-a/b)/((a/b)**k-1)
    assert c(13)*c(-12) == a*b
    k = b*r/c(13)
    assert c(8)+a/b*c(13)*k*k-2*a*r*k == c(8)-r*r*c(-12) < 0
    print("Physical effect probability = 0.64873, proposed lower bound exceeds 0.66.")


def brackets():
    def general(x):
        return (a+b*x)*(b+a*x)-a*x*x/b

    def uniform(x):
        return b*(b+a*x)/a-x*x

    def necessary(x):
        return b/a-x*x

    for f, x in [(general, 2523711), (uniform, 2764027), (necessary, 4403803)]:
        assert f(F(x, 10**7)) > 0 > f(F(x+1, 10**7))
    assert uniform(F("0.2232484") * 26/21) > 0
    assert r > F(".806") > F(".4403804")
    coeff = lambda n: b*((a/b)**n-a/b)/((a/b)**n-1)
    assert 0 < coeff(8) < b < a < coeff(-12)
    assert coeff(8)/coeff(-12) < b/a
    # The obstruction to extending the conditional inequality uses z^2=b/a.
    f, g, L = b+a*r, a*(1-r), F(100)
    assert b/a * f < b/a and g+f*L < L
    assert (b/a)/L - (b/a)/(g+f*L) < 0
    print("All root brackets, second derivatives and the conditional control passed.")


def mixture():
    # Positive amplitudes in the rectangle of the two-site mixture.
    m = F(3, 10)
    for i, j in product(range(30, 44), repeat=2):
        x, y = F(i, 100), F(j, 100)
        v = x*y/m
        assert x+y <= m+v and abs(x-y) <= v-m
        vertices = ((m, v), (v, m), (-m, -v), (-v, -m))
        assert all(u*w == x*y for u, w in vertices)


if __name__ == "__main__":
    spectral_counterexample()
    factorization()
    mixture()
    physical_effect()
    brackets()
    print("The strict rational counterexample and matrix-unit calculation passed.")
