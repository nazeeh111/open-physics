"""Exact arithmetic for the predictor bounds in paper/predictors.tex.

Run with python3 -B checks/predictors.py from problems/qubit-capacity.
Only Python's standard library is needed.
"""

from fractions import Fraction as F
from itertools import product
from math import comb


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


q = F(4873, 20000)
t = 1 - 4 * q / 3
p = (1 - q, q / 3, q / 3, q / 3)
a = p[0] + p[1]
b = (1 - t * t) / t**2
c = t**2 / (a - t**2)
gap = c - b
epsilon = 2 * t**2 * gap / ((1 - t) * c**2)


def verify_local_moments():
    """The three conjugation signs and their two covariance eigenvalues."""
    signs = [[1 if g in (0, j) else -1 for j in (1, 2, 3)]
             for g in range(4)]

    def mean(values):
        return sum(x * y for x, y in zip(p, values))

    for j in range(3):
        require(mean(row[j] for row in signs) == t, "sign mean")
        for k in range(3):
            covariance = mean((row[j] - t) * (row[k] - t) for row in signs)
            require(covariance == (1 if j == k else t) - t**2, "covariance")

    d = [-c * (row[0] + row[1] - 2 * t) / (2 * t) for row in signs]
    require(mean(x * x for x in d) == c, "norm of the comparison vector")
    for j in (0, 1):
        require(mean(x * row[j] for x, row in zip(d, signs)) == -t,
                "imaginary pairing")
    require(t**4 > (1 - t**2) * (a - t**2), "ideal helper gives strict gain")
    require(epsilon == F(647323072141, 10517759595464641), "Bell bound")
    require(0 < epsilon < F(1, 10000), "strictly positive Bell guarantee")


def tail_bounds(n, k, rate, upper):
    """Outward integer bounds on 10^27 times point and strict upper tail."""
    scale = 10**27
    u, v = rate.numerator, rate.denominator

    def divide(x, y):
        return (x + (y - 1 if upper else 0)) // y

    term = divide(scale * comb(n, k) * u**k * (v - u)**(n - k), v**n)
    start = term
    tail = 0
    for j in range(k, n):
        term = divide(term * (n - j) * u, (j + 1) * (v - u))
        tail += term
    return F(start, scale), F(tail, scale)


def verify_test(n, k, rate, target, lower_certificate):
    """Minimize the alternate error at null error at least one quarter."""
    require(0 < rate < F(1, 4), "decreasing likelihood ratio")
    pk, tail_p = tail_bounds(n, k, rate, upper=False)
    qk, tail_q = tail_bounds(n, k, F(1, 4), upper=True)
    require(qk > 0 and tail_q < F(1, 4), "valid interval directions")
    lower = tail_p + (pk / qk) * (F(1, 4) - tail_q)
    require(lower > lower_certificate > target, "separated Bell errors")
    print(f"{n} helpers, q={rate}: Bell error exceeds {lower_certificate}")


def verify_lengths():
    verify_test(46003, 11563, q, epsilon, F(61555, 10**9))
    improved = F(97, 400)
    T = 1 - 4 * improved / 3
    alpha = t**2 * (1 - T) * (1 + 3*T) / (T**2 * (1 - t) * (1 + 3*t))
    require(0 < t < T < 1, "helper improvement")
    require(F(128, 129) < alpha < F(129, 130), "maximum at order 129")
    verify_test(14186, 3581, improved, epsilon * 129 * alpha**128,
                F(29456, 10**7))
    s = F(2, 3)
    kappa = t**2 * (1 - s) / (s**2 * (1 - t))
    require(2 * epsilon * kappa**176 < 1 < 2 * epsilon * kappa**177,
            "centered degree comparison")


def verify_strings():
    def gain(length):
        total = 0
        for g in product(range(4), repeat=length):
            p0, p1 = 1, 1
            for j in g:
                p0 *= p[j]
                p1 *= p[j ^ 1]
            total += 2 * p0 * p1 / (p0 + p1)
        return total

    k1, k2 = gain(1), gain(2)
    require(k1 == 1 - t**2 / a, "single Pauli gain")
    require(k1 < t**2 and k2 > t**4 and k1*k2 > t**6,
            "pair and triple gains")
    u = [2*p[g ^ 1] / ((p[g] + p[g ^ 1]) * k1) for g in range(4)]
    z = u[1] - u[0]
    w = [-p[1] * z / a, p[0] * z / a, F(0), F(0)]
    delta = p[0] * p[1] * z**2 / a
    require(sum(x*y for x, y in zip(p, u)) == 1, "unbiased estimator")
    require(sum(x*y for x, y in zip(p, w)) == 0, "centered correction")
    require(sum(x*(y-1)**2 for x, y in zip(p, u)) == c, "site variance")
    variance = 0
    for i, j in product(range(4), repeat=2):
        row = u[i]*u[j] - w[i]*w[j]
        reverse = u[i ^ 1]*u[j ^ 1] - w[i ^ 1]*w[j ^ 1]
        require(p[i]*p[j]*row == p[i ^ 1]*p[j ^ 1]*reverse, "Hermitian edge")
        variance += p[i]*p[j]*(row - u[i] - u[j] + 1)**2
    require(variance == c**2 - delta**2, "second order variance")
    cutoff = (b**2 - variance) / (2*gap)
    require(13460 < cutoff < 13461, "interaction degree")
    print("Pauli gains and two-site correction verified through degree 13460")


if __name__ == "__main__":
    verify_local_moments()
    verify_lengths()
    verify_strings()
