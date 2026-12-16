"""Finite controls for arc endpoint messages and theta packing constants."""
from fractions import Fraction as Q
from itertools import product


def mul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)]
            for row in a]


def arc(z, counts):
    # Gauge-invariant kinetic kernel for four binary links on a square
    # after averaging vertex signs. The two spatial orbits are the face signs.
    gauge = [(1, )+u for u in product((-1, 1), repeat=3)]
    states = [(q, 1, 1, 1) for q in (-1, 1)]
    def kinetic(x, y):
        return sum(z**sum(x[i] != y[i]*g[i]*g[(i+1) % 4] for i in range(4))
                   for g in gauge)/len(gauge)
    k = [[kinetic(x, y) for y in states] for x in states]
    m = [[Q(1), Q(0)], [Q(0), Q(1)]]
    d = [[z, Q(0)], [Q(0), Q(1)]]
    zeta = min(min(row) for row in k)**2
    for steps in range(2, 10):
        m = mul(d, m)
        message = mul(k, mul(m, k))
        assert max(max(row) for row in message)*zeta <= min(min(row) for row in message)
        # Treating the shared intermediate slice as two independent
        # draws would assign a rank-one endpoint weight.
        assert message[0][0]*message[1][1] != message[0][1]*message[1][0]
        counts[0] += 1
        m = mul(m, k)


def packing(counts):
    for l in range(30, 60):
        for H in (l+2, l+3, 2*l+11, 13*l+1):
            gadgets = (H//(l+2))*(H//6)*H
            spare = H**3-gadgets*(3*l+7)
            assert spare % H == 0 and spare >= 0
            # if C_G <= 5, the score on each gadget is >= vertices + 1/2
            excess = 1-Q(5, l)-Q(10, l+4)
            assert excess > Q(1, 2)
            score = gadgets*(3*l+7+excess)+spare-2*(spare//H)
            b = Q(1, 36*(l+2))
            assert score >= (Q(1, 3)+b)*3*(H**3)-4*H**2
            counts[1] += 1


counts = [0, 0]
for i in range(1, 10):
    arc(Q(i, 10), counts)
packing(counts)
print(counts[0], "nonfactorizing bridge messages and", counts[1], "packing constants")
