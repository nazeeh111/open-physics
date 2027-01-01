"""Rational checks for the explicit estimates in main.tex. No dependencies."""
from fractions import Fraction as F
from math import comb, factorial


def rates(t):
    a, b = (1+t)/2, (1-t)/2
    return a, b, t*t/a, 4*a*b


def crossing():
    left = F(757442324, 10**9)
    right = left + F(1, 10**9)
    for t, positive in ((left, True), (right, False)):
        _, _, c, alpha2 = rates(t)
        assert (c*c < alpha2) == positive
    print("Crossing bracket [0.757442324, 0.757442325] verified.")


def distance(t):
    a, b, c, alpha2 = rates(t)
    omega = F(591, 1000)
    assert c**20 * a/b < omega**20
    assert alpha2 > F(737, 1000)**2
    assert t/a < F(807, 1000)
    rate = F(9, 10)
    assert omega**2 < rate**4 * alpha2
    # (1 + 7 (a/b)^(1/4)) / (1 - omega) < 32.
    assert (32*(1-omega)-1)**4 > 7**4 * a/b
    d = 512
    assert 32**2 * (d+1) * rate**(2*d) * 2**(d//4) < 1
    assert 2 * rate**8 * F(d+2, d+1)**4 < 1
    # A sufficient cutoff for the finite support recursion in the README.
    # For k extra wires the row majorant acquires at most a factor 11**k.
    assert (1-omega) < F(1,2) and c > F(1,2)
    assert 11**2*b**2*(1-t) > 1
    assert 32**2 * 65 * rate**128 < 1
    assert 11**2 * rate**64 * F(97,65) < 1
    assert 2**2 * rate**16 * F(73,65) < 1
    assert 1/b < sum(F(2)**j/factorial(j) for j in range(8))
    # Lower bound on the logarithmic size of a greedy packing.
    assert F(3,2)**32 > 2 * 3**8
    print("The r=1/20 packing and row-sum bounds hold from n=2048.")


def two_words(t):
    a, b, c, alpha2 = rates(t)
    rho = F(603, 1000)
    assert c**16 * a/b < rho**16
    # exp(5/3) exceeds a/b by its positive Taylor partial sum.
    log_upper = F(5, 3)
    assert sum(log_upper**j/factorial(j) for j in range(10)) > a/b
    # Compare max(4,d log(a/b)) to the middle layer. At d>=10
    # the explicit *upper bound* uses d*5/3, regardless of log(a/b).
    ratios = []
    for d in range(2, 12):
        center = (1+d%2)*comb(d, d//2)*a**(d//2)*b**((d+1)//2)
        ratios.append(max(F(4), d*log_upper)*rho**d / (16*center))
    assert max(ratios) < F(4,5)
    for d in (10, 11):
        assert rho**2/alpha2 * F(d+2, d) * F(d+3, d+1) < 1
    # The estimate for all d >= 6 decreases in d.
    assert rho + rho**5 < 1-(t/a)**6
    w = (t/a)**2
    for d, bound in enumerate((896, 863, 890, 950), 2):
        for j in range(1, d):
            before_tilt = c**j + c**(d-j) - (
                a**d * w**d * (2-w**j-w**(d-j)) / (1-w**d)
            )
            assert before_tilt > 0
            assert before_tilt**16 * (a/b)**d < F(bound, 1000)**16
    print("The r=1/16 corner and nonconstant-word estimates passed.")


def excitation(t):
    """One excitation, including an arbitrary coefficient on the blank."""
    a, b, c, _ = rates(t)
    s = F(1,24)
    mu = 1-(1-c)**2
    delta = min((b/a)/(2*(1+t*t/b)), 1-mu)/2
    assert delta > F(1,80)
    assert (1-mu)/8 > F(1,50)  # -log(mu) >= 1-mu.
    L = 3*max(1, t*t/(a*b))
    b0 = 2*L
    assert b0 < 22
    assert 2*b0 < sum(F(4)**j/factorial(j) for j in range(10))
    # C_0 = (1+4*a/b)^(1/4)*L^(1/24).
    assert (1+4*a/b)**6 * L < 3**24
    assert 3*3*22 < sum(F(6)**j/factorial(j) for j in range(10))
    assert s * min(F(1,101), F(1,961)) > F(1,25000)
    print("The r=1/25000 excitation bound passed.")


def ghz(t, d, r):
    """Arithmetic-mean violation test for a single length, without taking roots."""
    a, b, _, _ = rates(t)
    plus = (a**d + b**d + t**d) / 2
    minus = (a**d + b**d - t**d) / 2
    score = sum((p-b**d)**2 / ((1-r)*p+r*q)
                for p,q in [(plus,minus),(minus,plus)])
    for j in range(1, d):
        p, q = a**(d-j)*b**j, b**(d-j)*a**j
        score += comb(d,j)*(p-q)**2/(2*(p+q))
    return score


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    t = F(10127, 15000)
    assert 3*(1-t)/4 == F(4873, 20000)
    crossing()
    distance(t)
    two_words(t)
    excitation(t)
    # Both sides must be exercised. An arithmetic violation supplies an
    # actual matrix, by the weighted score maximizer in the paper.
    assert ghz(t, 32, F(1,16)) < 1
    assert ghz(F(4,5), 32, F(1,16)) > 1
    print("The two opposite GHZ controls passed.")


if __name__ == "__main__":
    main()
