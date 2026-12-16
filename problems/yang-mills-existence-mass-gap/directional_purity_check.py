"""Exact finite checks for the directional purity criterion. Python 3.10+."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement


def inverse_exp(u):
    """Rational upper and lower bounds on exp(-u) for 0 < u < 4."""
    assert 0 < u < 4
    term = total = Q(1)
    for i in range(1, 57):
        term *= u / i
        total += term
    tail = term * u / 57 / (1 - u / 58)
    return 1 / (total + tail), 1 / total


def log_one_plus(v):
    assert 0 < v < 1
    total = sum((-1) ** (i + 1) * v**i / i for i in range(1, 13))
    return total, total + v**13 / 13


def D_bounds(u):
    a, b = inverse_exp(u)
    lo, hi = log_one_plus(a)[0], log_one_plus(b)[1]
    low = (1 + a) / (1 - a) * ((1 + a*a) * lo / b + u*a)
    high = (1 + b) / (1 - b) * ((1 + b*b) * hi / a + u*b)
    return low, high


def critical_interval():
    lower, upper = Q("3.48537679350"), Q("3.48537679351")
    assert lower < 3 * D_bounds(lower)[0]
    assert upper > 3 * D_bounds(upper)[1]
    vlo, vhi = inverse_exp(upper)[0], inverse_exp(lower)[1]
    xlo = 2 * vlo / (1 + vlo*vlo)
    xhi = 2 * vhi / (1 + vhi*vhi)
    assert Q("0.06122693220") < xlo < xhi < Q("0.06122693222")
    assert Q("0.05769447641") < xlo / (1 + xlo)
    assert xhi / (1 + xhi) < Q("0.05769447642")
    print("3.48537679350 < u* < 3.48537679351")
    print("0.06122693220 < sech(u*) < 0.06122693222")


def spectrum_checks():
    """Vectors p_i proportional to k_i^2. The power 3/2 can be checked exactly."""
    tested = equal = strict = 0
    for length in range(1, 7):
        for k in combinations_with_replacement(range(11), length):
            total = sum(i*i for i in k)
            if total == 0:
                continue
            p = [Q(i*i, total) for i in k]
            P = sum(z*z for z in p)
            if P <= Q(1, 2):
                continue
            prod = (1 - P) / 2  # product of the two comparison entries
            assert p[-1] > Q(1, 2)
            assert p[-1]*(1 - p[-1]) <= prod
            sums = [Q(2), Q(1)]
            for r in range(2, 7):
                sums.append(sums[-1] - prod*sums[-2])
                assert sum(z**r for z in p) >= sums[-1]
            # (s^(3/2)+t^(3/2))^2 = 1-3st+2(st)^(3/2)
            a = Q(sum(i**3 for i in k)**2, total**3) - (1 - 3*prod)
            assert a <= 0 or a*a <= 4*prod**3
            x = 1/P - 1
            doubled = P**2/sum(z**4 for z in p) - 1
            rhs = x*x/(2 - x*x)
            assert doubled <= rhs
            if sum(i != 0 for i in k) <= 2:
                assert doubled == rhs
                equal += 1
            else:
                assert doubled < rhs
                strict += 1
            tested += 1
    print(f"{tested} spectra, {equal} equalities and {strict} strict doubling bounds")


def partition_checks():
    """A symmetric two-color trace Z(V)=c^V+(c r)^V, changing one side."""
    tested = 0
    for k in range(2, 6):
        for m, n in ((2, 3), (3, 4), (4, 4)):
            V = k * (2*k) * m * n
            W = (k+1) * (2*k) * m * n
            for r in (Q(1, 2), Q(9, 10), Q(99, 100)):
                z = r**V
                for c in (Q(1, 2), Q(1), Q(2)):
                    def partition(volume):
                        return c**volume + (c*r)**volume

                    def purity_ratio(volume):
                        return partition(volume)**2 / partition(2*volume)

                    assert purity_ratio(V) == (1+z)**2 / (1+z*z)
                    # Power (k+1)/k applied along time. The binary bound is exact.
                    ratio = purity_ratio(W)
                    assert ratio == (1+r**W)**2 / (1+r**(2*W))
                    # Changing the spatial side 2k to 2(k+1) gives the same volume W.
                    # Raise to the kth power to check the spatial bound rationally.
                    assert (ratio*(1+r**(2*W)))**k <= (1+z)**(2*(k+1))
                    tested += 1
    print(f"{tested} rectangular checks with all three bulk normalizations")


def integer_step_checks():
    """Rational guards used in the ODE comparison."""
    upper = Q(40, 361)*Q(461, 400) + Q(21, 19)*Q(21, 200)
    assert upper < Q(1, 4)
    for k in range(2, 2002):
        h = Q(1, k)
        b = 1 + h
        c = 1 + Q(1, k + 1)
        assert b/c == 1 + h*h/(1+2*h) >= 1 + h*h/2
    print("2000 rounding checks")


if __name__ == "__main__":
    critical_interval()
    spectrum_checks()
    partition_checks()
    integer_step_checks()
