"""Exact two-phase spectral comparisons on a four-state stationary chain."""
from fractions import Fraction as Q


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def apply(O, u):
    return [dot(v, u) for v in O]


def moments(O, v, g):
    y = apply(O, v)
    norm = dot(v, v)
    mean = dot(v, y)/norm
    rel = [b-mean*a for a, b in zip(v, y)]
    eig = ([1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1])
    spec = [dot(rel, e)**2/(4*norm) for e in eig]
    return mean, dot(g, spec), spec


def residual(O, g):
    a, b, _ = moments(O, [Q(1)]*4, g)
    cost = b
    for i in (0, 1):
        v = [Q(j//2 == i) for j in range(4)]
        c, d, _ = moments(O, v, g)
        cost -= (d+g[0]*(c-a)**2)/2
    return cost


def main():
    phase = [[Q(i == j)*(-1)**(i//2) for j in range(4)] for i in range(4)]
    flip = [[Q((i+2) % 4 == j) for j in range(4)] for i in range(4)]
    signed = [[Q((i+1) % 2 == j % 2 and i//2 == j//2)*(-1)**i
               for j in range(4)] for i in range(4)]
    one = [Q(1)]*4
    assert moments(phase, one, one)[2] == [0, 1, 0, 0]
    assert residual(phase, one) == 0
    assert residual(flip, one) == -2
    for k in range(1, 28):
        # Powers of the positive product chain with slow sign eigenvalue
        # 1-e and fast sign eigenvalue 1/3, so the four eigenvalues are below.
        e = Q(1, 2**k)
        g = [Q(1), 1-e, Q(1, 3), (1-e)/3]
        assert residual(phase, g) == -e
        assert abs(residual(signed, g)) <= e
        assert residual(signed, one) == 0
    print("54 local contrasts, correct winding atom, rejected unrestricted flip")


if __name__ == "__main__":
    main()
