"""Check phase-matched and mismatched four-tuples on four positive paired distributions.

Each phase is specified by its exponent on the imaginary unit. The test
calculates the quotient of the actual four Bell insertion columns. For
a mismatched tuple only this choice of input columns is tested.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product


def inverse(bit, slot, setting, player, exponents):
    phase = 0
    if bit:
        if slot == 2-setting:
            phase = exponents[2*setting+player]
        else:
            slot = 1+setting-slot
    i, j = divmod(slot, 2)
    a, b, c = bit ^ i, bit ^ j, bit ^ i ^ j
    return ((a, b, c) if player == 0 else (b, a, c)), phase


def check(t, phases):
    s = 2/t
    e = 1+16/(s-1-t)
    p = (4+s)/(2*(8+s+e))
    q = Q(1, 2)-p
    rho = sum(phases[:2]) % 4
    match = rho == sum(phases[2:]) % 4
    vectors = [defaultdict(lambda: [Q(0), Q(0)]) for _ in range(4)]

    def add(group, key, phase, amplitude):
        vectors[group][key][phase % 2] += -amplitude if phase % 4 >= 2 else amplitude

    # Omit the common Bell insertion factor of 1/2.
    for i, j, a in product(range(2), repeat=3):
        b = (a, a, a)
        phase = 0 if a else rho
        add(0, ((i, j), (i, j, a), b), phase, 4/(e-1))
        add(3, ((i, j), b, (i, j, a)), phase, 4/(e-1))
    for i, j, k, m in product(range(2), range(2), range(3), range(2)):
        u, x = inverse(j if m else i, k, m, 0, phases)
        v, y = inverse(i if m else j, k, m, 1, phases)
        add(1+m, ((i, j), u, v), (0 if k else rho)+x+y, t if k == 2-m else 1)
    support = set(key for v in vectors for key in v)
    num = sum(sum(v[key][j] for v in vectors)**2 for key in support for j in (0, 1))
    den = sum(sum(a*a+b*b for a, b in v.values())/w
              for v, w in zip(vectors, (p, q, q, p)))
    value, target = num/den, (4+s)*q/4
    if (value != target if match else value >= target):
        raise ArithmeticError((t, phases, value, target))
    return match


if __name__ == "__main__":
    trials = [check(t, z) for z in product(range(4), repeat=4)
              for t in (Q(1, 10), Q(1, 5), Q(3, 8), Q(39, 100))]
    print(len(trials), "physical checks,", sum(trials), "attaining tuples")
