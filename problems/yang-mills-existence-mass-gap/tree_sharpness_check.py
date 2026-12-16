"""Kernel lower example for a coordinate tree in an open box."""

from itertools import product


def trial(q):
    def step(x, i):
        return x[:i]+(x[i]+1,)+x[i+1:]

    def phi(x):
        return x[2]*(-1)**x[3]

    def velocity(x, i):
        if not any(x[:i]):
            return 0
        return phi(step(x, i))-phi(x)

    cost = t_cost = side = 0
    for x in product(range(q), repeat=4):
        if x[3] + 1 < q:
            speed = velocity(x, 3)**2
            t_cost += speed
            if not x[0]:
                side += speed
        for i in range(4):
            for j in range(i+1, 4):
                if max(x[i], x[j]) == q-1:
                    continue
                cost += (velocity(x, i)+velocity(step(x, i), j)
                         -velocity(step(x, j), i)-velocity(x, j))**2
    assert cost == 4*(q-1)**2 + 2*q*(q-1)
    assert t_cost == 4*q*q*(q-1)*sum(z*z for z in range(q))
    assert t_cost == q*side


if __name__ == "__main__":
    for side in range(2, 8):
        trial(side)
    print("Coordinate-tree sharpness examples:", 6)
