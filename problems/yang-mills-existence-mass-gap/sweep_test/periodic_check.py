"""Exact finite checks of periodic reflected differences and a two-boundary obstruction."""

from fractions import Fraction as Q


def multiply(a, b):
    columns = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) for col in columns] for row in a]


def path_kernel(epsilon):
    epsilon = Q(epsilon)
    size = 5
    p = []
    for i in range(size):
        row = []
        for j in range(size):
            if i == j:
                entry = Q(3, 4) if i in (0, size - 1) else Q(1, 2)
            elif abs(i - j) == 1:
                entry = Q(1, 4)
            else:
                entry = Q(0)
            row.append((1 - epsilon) * entry + epsilon / size)
        p.append(row)
    return p


def powers(p, n):
    result = [[[int(i == j) for j in range(len(p))] for i in range(len(p))]]
    for _ in range(n):
        result.append(multiply(result[-1], p))
    return result


def endpoint_example():
    # Stochastic path 0..4; one calibrated two-letter insertion has slab
    # matrix C[0,4]=1. One extra transfer step on each side gives B=P C P.
    p = path_kernel(0)
    r = powers(p, 8)
    z = sum(r[8][i][i] for i in range(5))
    assert r[3][0][4] == 0 and r[5][4][0] == Q(3, 256)
    assert z == Q(48559, 32768)
    b04 = p[0][0] * p[4][4]
    # P_eps^3(0,4) = (1-(1-eps)^3)/5; leading coefficient is 3/5.
    coefficient = b04**2 * r[5][4][0] / (z * Q(3, 5))
    assert coefficient == Q(405, 97118)
    for eps in (Q(1, 100), Q(1, 1000), Q(1, 10000)):
        pe = path_kernel(eps)
        rr = powers(pe, 8)
        assert rr[3][0][4] == (1 - (1 - eps)**3) / 5
        z = sum(rr[8][i][i] for i in range(5))
        term = (pe[0][0] * pe[4][4])**2 * rr[5][4][0] / (z * rr[3][0][4])
        print(f"epsilon={eps}, one endpoint contributes {float(term):.6f} to the squared norm")
    print("Limiting coefficient of its 1/epsilon divergence:", coefficient)


def difference_example():
    # Positive spectrum, repeated eigenvalue, nonsymmetric insertion weights.
    p = [Q(1), Q(1, 2), Q(1, 2), Q(1, 5)]
    weights = [[Q((2 * i + 3 * j + 1)**2) for j in range(4)] for i in range(4)]
    for width in (1, 2, 3):
        m = 16
        c = [sum(weights[i][j] * p[i]**(m - s) * p[j]**s
                 for i in range(4) for j in range(4)) for s in range(m + 1)]
        delta = [c[s] - 2 * c[s + width] + c[s + 2 * width]
                 for s in range(m + 1 - 2 * width)]
        for s, value in enumerate(delta):
            direct = sum(weights[i][j] * (p[i]**width - p[j]**width)**2
                         * p[i]**(m - 2 * width - s) * p[j]**s
                         for i in range(4) for j in range(4))
            assert value == direct and value >= 0
        assert all(y*y <= x*z for x, y, z in zip(delta, delta[1:], delta[2:]))
    print("Three slab widths: adjoint difference identity and all interior minors pass.")


if __name__ == "__main__":
    endpoint_example()
    difference_example()
