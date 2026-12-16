"""Exact finite checks for the many-center and orbital-grid estimates."""
from fractions import Fraction as Q
from itertools import product


def orbit(d, m, n):
    """Average Newton kernel in sup metric, omitting diagonal."""
    previous = n**m
    total = Q(0)
    for j in range(1, n):
        cumulative = (n * (2 * j + 1) - j * (j + 1)) ** m
        pairs = cumulative - previous
        assert 0 < pairs <= n**m * 2 * m * (3*j)**(m-1)
        total += pairs * Q(n, j)**(d-2)
        previous = cumulative
    assert previous == n**(2*m)
    return total / n**(2*m)


def main():
    # A fixed compact boost family must handle timelike, lightlike and
    # spacelike sequences without a small angular denominator.
    count = 0
    for t, x in product(range(-50, 51), range(51)):
        sign = 1 if t >= 0 else -1
        D = Q(5*x + sign*3*t, 4)
        T = Q(5*t + sign*3*x, 4)
        assert D >= Q(3, 4)*(abs(t)+x)
        assert T*T-D*D == t*t-x*x
        assert abs(T)+D <= 2*(abs(t)+x)
        count += 1
    tests = 0
    for d, n in product(range(3, 10), range(1, 65)):
        m = d-1
        assert orbit(d, m, n) <= 2*m*3**(m-1)
        tests += 1
    # Removing one orbital dimension makes the normalized sum divergent.
    # In d=3 the exact 1-dimensional grid value is 2 H_(n-1)-2(n-1)/n.
    last = Q(0)
    for k in range(1, 11):
        n = 2**k
        value = orbit(3, 1, n)
        assert value == 2*sum(Q(1,j) for j in range(1,n))-2*Q(n-1,n)
        assert value > last
        last = value
    assert last > 13
    # A single-entry matrix translated by real characters can have zero
    # average while state and operator are jointly rotated with expectation 1.
    # This distinguishes a weighted estimate from an unweighted average.
    signs = [(-1)**j for j in range(20)]
    assert sum(signs) == 0
    assert sum(Q(2*a*a, 2) for a in signs) == len(signs)
    print(f"{count} boost checks, {tests} grid bounds, ten lower-dimensional "
          "harmonic divergences and one phase-sensitive control passed")


if __name__ == "__main__":
    main()
