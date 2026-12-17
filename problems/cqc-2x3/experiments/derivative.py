"""Exact sign checks for a failed pointwise way to compare entropy derivatives."""
from fractions import Fraction as F


# Conditional X,Z coordinates for the three equiprobable Fourier outcomes.
states = [(F(92, 100), F(7, 100)), (F(88, 100), F(13, 100)),
          (F(90, 100), F(10, 100))]
mean = states[2]


def check(condition):
    if not condition:
        raise ValueError('exact comparison failed')


def pointwise(t):
    def evaluate(x, z):
        def f(a):
            return a / (1 - t * t * a)
        return f(x*x + z*z) - f(x*x)

    return sum(evaluate(x, z) for x, z in states) / 3 - evaluate(*mean)


def interval(heat, terms=192):
    # For the gap use g(sqrt(u)), for its derivative use sqrt(u) atanh sqrt(u).
    def values(u):
        check(0 <= u < 1)
        power = F(1)
        lower = F(0)
        for k in range(1, terms + 1):
            power *= u
            lower += power / ((2*k-1) * (1 if heat else 2*k))
        upper = lower + power*u / ((2*terms+1) * (1-u))
        return lower, upper

    lo, hi = F(0), F(0)
    for (x, z), weight in zip(states, [1, 1, -2]):
        for u, w in [(x*x + z*z, weight), (x*x, -weight)]:
            a, b = values(u)
            lo += min(w*a, w*b)
            hi += max(w*a, w*b)
    return lo/3, hi/3


def main():
    check(all(sum(h for h in col) == 3*m for col, m in zip(zip(*states), mean)))
    check(all(0 <= x*x + z*z < 1 for x, z in states))
    check(pointwise(F(1)) == F(-9034666975, 2394410558688))
    check(pointwise(F(99, 100)) < 0)
    print('Pointwise difference at 1:', pointwise(F(1)))
    for label, heat in [('Derivative', True), ('Gap', False)]:
        lo, hi = interval(heat)
        scale = 10**10
        a, b = int(lo*scale), int(hi*scale)+1
        check(F(0) < F(a, scale) <= lo <= hi <= F(b, scale))
        print(label, 'in units of 10^-10 nats:', a, b)


if __name__ == '__main__':
    main()
