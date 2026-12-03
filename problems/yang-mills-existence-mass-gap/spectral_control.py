"""Exact positive spectral measures with matching susceptibility and Taylor data."""
from fractions import Fraction as Q
from math import comb, exp


def solve(matrix, rhs):
    rows = [row[:] + [y] for row, y in zip(matrix, rhs)]
    size = len(rows)
    for i in range(size):
        pivot = next(j for j in range(i, size) if rows[j][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j in range(size):
            if i != j:
                factor = rows[j][i]
                rows[j] = [x - factor * y for x, y in zip(rows[j], rows[i])]
    return [row[-1] for row in rows]


def example(order):
    size = order + 3
    nodes = [Q(1, i + 2) for i in range(size)]
    matrix = [[x**k for x in nodes] for k in range(order + 2)]
    matrix.append([x / (1-x) for x in nodes])
    # Tail atoms at u_j=1-2^-j with weights 3*4^-j, j>=1.
    targets = [sum(Q(3 * (-1)**i * comb(k, i), 2**(2+i)-1)
                   for i in range(k+1)) for k in range(order+2)]
    targets.append(Q(2))  # sum of 3*4^-j*(2^j-1)
    correction = solve(matrix, targets)
    original = Q(1, size)
    epsilon = min(original / (2*c) for c in correction if c > 0)
    weights = [original - epsilon*c for c in correction]
    assert min(weights) >= original/2
    for row, moment in zip(matrix, targets):
        assert sum(v*w for v,w in zip(row, weights)) + epsilon*moment == original*sum(row)
    return epsilon


def layer_control(h):
    period = 4*h
    r = exp(-1/h)
    values = [(n == 0) + (r**n + r**(period-n))/(h*(1-r**period))
              for n in range(period)]
    assert sum(values) < 4
    assert all(values[n-1] - 2*values[n] + values[n+1] >= -1e-13
               for n in range(2, period-1))
    assert h * values[h] >= exp(-1) - 1e-12
    return h * values[h]


if __name__ == "__main__":
    for degree in (0, 2, 4, 8):
        print(f"Order {degree}: exact positive gapless tail weight {example(degree)}")
    for h in (4, 16, 64):
        print(f"Lag {h}: lag times covariance {layer_control(h):.8f}")
