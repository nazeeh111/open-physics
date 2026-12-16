"""Rational controls for the orbit and sublinear pressure reviews."""
from fractions import Fraction as F
from itertools import product


def rates():
    q = F(1, 100)
    assert 1 + 4*q + 3*(2*q-F(3, 8)) == -F(1, 40)
    assert 3*(F(1, 2)-F(7, 8)+F(1, 64)) == -F(69, 64)
    assert 128*F(1, 8) == 16
    count = 0
    for k, beta in product(range(1, 7), range(1, 22)):
        for s in range(1, k*beta+1):
            b = beta+s
            a = F(s*s, b)
            delta = F(1, 47)
            r2 = delta*s/b
            assert s*r2 == delta*a
            assert beta*r2*r2 >= delta*delta*a/(1+k)
            count += 1
    for root, logb, den in product(range(2, 14), range(1, 10), range(2, 21)):
        beta = root**2
        h = F(1, den)
        e2 = F(logb, root**3)/h**2
        assert beta*h*h*F(root, logb)*e2 == 1
    print("Tail and scale controls:", count, "plus", 12*9*19, "terminal coefficients")


def geometry():
    count = 0
    for x in product(range(4), repeat=4):
        for i in range(4):
            steps = [j for j in range(4) for _ in range(x[j])]+[i]
            swaps = 0
            while any(a>b for a, b in zip(steps, steps[1:])):
                j = next(j for j, (a, b) in enumerate(zip(steps, steps[1:])) if a>b)
                steps[j], steps[j+1] = steps[j+1], steps[j]
                swaps += 1
            assert swaps == sum(x[i+1:])
            count += 1
    covers = 0
    for k in range(2, 31):
        for b in range(1, k+1):
            n = 731
            assert k*(n-1+4-4*n)-(k*n-b+4*b-4*k*n) == 3*(k-b)
            covers += 1
    print("Tree fillings:", count, "central cover budgets:", covers)


if __name__ == "__main__":
    rates()
    geometry()
