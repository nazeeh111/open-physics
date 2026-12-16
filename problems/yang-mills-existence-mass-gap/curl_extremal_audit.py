"""Closed-form controls for the sharpened curl measure estimates."""
from math import exp, factorial, log, cos


def test_mass():
    # Restrict the kernel to [2 M, 3 M], M=max(1,sqrt(z)).
    # In either regime this gives c1 min(z^2,1/z).
    c1 = 3**2.5/4**12
    count = 0
    for t in [2*log(3), 5., 10., 50., 100., 750.]:
        for j in [2*log(3), 4., 21., 45., 100., 780.]:
            lm = max(0, (t-j)/2)
            assert log(3) + lm <= t/2+1.e-12
            lz = t-j
            exact = 2*lz+2.5*log(3)+(5-12+1)*lm-12*log(4)
            assert abs(exact-(log(c1)+min(2*lz,-lz))) < 1.e-10
            count += 1
    # Confirm compensation in both parameter ranges by the log ratios.
    for cost in (1.e-22, 1., 1.e20, 1.e100):
        j = max(100., 2*cost/(5544*c1))
        assert log(c1)+log(j) >= log(cost/5544)
        assert log(c1) + j-log(j) >= log(cost*8/693)
        # Starting deletion before half the log position loses the bound.
        assert log(c1)+log(max(j, 1000.))-.2*max(j, 1000.) < log(cost/5544)
    print("Extremal measure logs checked", count)


def test_profile():
    assert cos(1) > .5
    exact = exp(-10)*(8**12-6**12)/48
    assert 60000 < exact < 65000
    for r in [1.e2, 1.e3, 1.e8, 1.e14]:
        z = log(r)**2
        term = lambda n: factorial(n)*sum(z**j/factorial(j) for j in range(n+1))
        # Factoring out R^10*exp(-a_R R), this is the remaining upper ratio.
        assert (term(9)+term(10))/z**10 < 4
    print("Smearing constant and Abel tail checked", exact)


if __name__ == "__main__":
    test_mass()
    test_profile()
