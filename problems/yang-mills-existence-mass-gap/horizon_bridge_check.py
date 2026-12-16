"""Controls for the OU potential and finite bridge weights."""
from itertools import product
from math import sqrt, exp, asinh, acosh, pi, log


def check_energy(K, pattern):
    lengths = [pattern[i % len(pattern)] for i in range(K)]
    # Equal atom masses at points of a partition.
    a = [0.]
    for step in lengths:
        a.append(a[-1]+step)
    total = a[-1]
    var = sum(exp(-abs(x-y)) for x, y in product(a, repeat=2))
    assert var >= 2*len(a)**2/(total+2)-1e-12
    for x in a:
        potential = exp(-x)+exp(x-total)+(1-exp(-x))+(1-exp(x-total))
        assert abs(potential-2) < 1e-12


def check_weight(mu, eta):
    T = sqrt(1+(mu+12*eta)/4)
    D = 6*eta/(T+1)
    A = mu/2+D
    c = sqrt(mu*T/(2*(T+1))*(A+2+2*T))
    B = A*A-c*c
    mid = sqrt(1+A+B/4)
    assert abs(mid-T) < 1e-12
    assert abs((A+B/2)/mid-D) < 1e-12
    assert abs(2*(A-D)-mu) < 1e-12
    assert abs(12*eta*(2*(T-1)-D)/mu-D) < 1e-9
    optimal = 4*asinh(sqrt(mu/(8*(T+1))))
    assert abs(2*acosh(1+mu/(4*(T+1)))-optimal) < 1e-10
    if eta == 0:
        assert abs(2*asinh(sqrt(mu)/2)-optimal) < 1e-12
        assert optimal*optimal >= mu/(1+mu/pi**2)-1e-12

    def integral(f):
        n = 800
        return sum((1 if j in (0, n) else 4 if j % 2 else 2)*f(j/(2*n)) for j in range(n+1))/(3*n)

    def H(t):
        return sqrt(1+2*A*t+B*t*t)

    assert abs(integral(lambda t: c*c/H(t)**3)-mu) < 1e-8
    assert abs(integral(lambda t: c/H(t)**2)-optimal) < 1e-9
    # Kernel comparison with a constant test by the Rayleigh bound.
    integral_form = 1/12+(1+3*eta/4)/mu
    assert 1/sqrt(integral_form) <= optimal+1e-8


if __name__ == "__main__":
    energy = checked = 0
    for K, levels in product(range(1, 41), ((.15,), (.3, .02), (.03, .05, .6))):
        check_energy(K, levels)
        energy += 1
    for mu, eta in product((.0001, .01, .1, .5, 1., 2., 5.), (0., .01, .5, 1., 2.)):
        check_weight(mu, eta)
        checked += 1
    print(energy, "OU controls,", checked, "optimized spatial and temporal profiles")
