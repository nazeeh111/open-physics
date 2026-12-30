"""Independent exact checks for the all-sign experiment.

Python 3.11+, standard library. Every decision uses rational arithmetic.
Each matched-probability witness uses exact endpoint inequalities with
the intermediate value theorem. No global optimum follows from a test.
"""

from fractions import Fraction as F
from itertools import product
from math import prod


def require(truth, message):
    if not truth:
        raise ArithmeticError(message)


def prob_scale(q):
    return F(q - 1, q) ** (q - 1) / q


def modes(k):
    m = k // 2
    return {"separated": [(1, 0), (0, 1)] * m, "paired": [(1, 1), (0, 0)] * m}


def target(q, k, x):
    return (x ** (2 * q - 1) * (1 - x * x) / prob_scale(q)) ** k


def inspect_cycle(q, k, state, rows):
    """Enumerate all label words. Distinct indices need not be distinct masses."""
    require(sum(state) == 1 and min(state) >= 0, "spectrum")
    require(len(rows) == k, "slots")
    require(all(sum(c) == k // 2 for c in zip(*rows)), "inventories")
    norms = {
        (0, 0): F(1),
        (1, 0): F(4),
        (0, 1): F(4),
        (1, 1): F(q - 2, q) ** (q - 2) * F(2, q) ** 2,
    }
    A = prod(norms[r] for r in rows) / prob_scale(q) ** k
    T = sum(target(q, k, x) for x in state)
    P = sum(x**k for x in state)
    probabilities = {}
    for a, b in set(rows):
        probabilities[a, b] = [
            (x ** (q - a - b) * (1 - x) ** a * (1 + x) ** b) ** 2 / norms[a, b] for x in state
        ]
    laws = [F(0)] * 4
    for labels in product(range(len(state)), repeat=k):
        weight = prod(state[i] for i in labels)
        passed = prod(probabilities[row][i] for row, i in zip(rows, labels, strict=True))
        positive = F(1) if len(set(labels)) == 1 else F(1, 2)
        laws[0] += weight * passed * positive
        laws[1] += weight * passed * (1 - positive)
        laws[2] += weight * (1 - passed) * positive
        laws[3] += weight * (1 - passed) * (1 - positive)
    V = T / A
    S = prod(sum(x * p for x, p in zip(state, probabilities[row], strict=True)) for row in rows)
    E = S - V
    require(E >= 0, "mixed contribution")
    expected = [V + E / 2, E / 2, (1 + P) / 2 - V - E / 2, (1 - P) / 2 - E / 2]
    require(laws == expected and min(laws) >= 0 and sum(laws) == 1, "cycle distribution")
    return laws, T, A, P


def check_cycle():
    count = 0
    for q in (7, 17):
        for k in (2, 4):
            for rows in modes(k).values():
                for state in (
                    [F(1), F(0), F(0)],
                    [F(1, 2), F(1, 2), F(0)],
                    [F(1, 3)] * 3,
                    [F(2, 3), F(1, 4), F(1, 12)],
                    [1 - F(1, q), F(1, 2 * q), F(1, 2 * q)],
                ):
                    inspect_cycle(q, k, state, rows)
                    count += 1
    print(count, "exact four-outcome laws from label words")


def check_rotation():
    """Rational orthogonal map fixing (1,1,1). Purity is exactly fixed."""
    q = 9
    v = [1 - F(1, q), F(1, 4 * q), F(3, 4 * q)]
    count = 0
    for digits in (6, 50, 150):
        t = F(1, 10**digits)
        z = [
            x + 2 * t * (v[i - 1] - v[(i + 1) % 3] + t * (1 - 3 * x)) / (1 + 3 * t * t)
            for i, x in enumerate(v)
        ]
        for rows in modes(2).values():
            a, T, A, P = inspect_cycle(q, 2, v, rows)
            b, T1, _, P1 = inspect_cycle(q, 2, z, rows)
            require(P == P1 and T != T1, "matched purity, unmatched targets")
            require(t / 100 < abs(T1 - T) < 100 * t, "target shift")
            # Squared Hellinger distance lies between D/2 and D.
            D = sum((x - y) ** 2 / (x + y) for x, y in zip(a, b, strict=True) if x + y)
            ratio = A * D / (T1 - T) ** 2
            require(F(1, 100) < ratio / 2 and ratio < 100, "Hellinger bounds")
            count += 1
    print(count, "exact equal-purity tests down to 10^(-150)")


def check_endpoints():
    count = 0
    for k, q in product((2, 4, 6, 8), (16, 32)):
        for y in (F(1), F(11, 10)):
            P = (1 - y / q) ** k + (y / q) ** k
            previous = target(q, k, 1 - y / q) + target(q, k, y / q)
            tails = [(F(1, 4), F(3, 4)), (F(1, 2),) * 2, (F(1, 5),) * 5, ()]
            for z in tails:
                c = sum(t**k for t in z)
                low, high = F(0), y / q
                for _ in range(64):
                    s = (low + high) / 2
                    if (1 - s) ** k + c * s**k > P:
                        low = s
                    else:
                        high = s
                require((1 - low) ** k + c * low**k >= P, "left inverse endpoint")
                require((1 - high) ** k + c * high**k <= P, "right inverse endpoint")
                # Every eigenvalue stays on the increasing branch of tau.
                require(max(1 - low, high) ** 2 < F(2 * q - 1, 2 * q + 1), "tau branch")
                T_low = target(q, k, 1 - high) + sum(target(q, k, t * low) for t in z)
                T_high = target(q, k, 1 - low) + sum(target(q, k, t * high) for t in z)
                require(previous < T_low <= T_high, "strict ordering at matched purity")
                previous = T_high
                count += 1
    print(count, "rational root enclosures separating targets at fixed sign mean")


if __name__ == "__main__":
    check_cycle()
    check_rotation()
    check_endpoints()
