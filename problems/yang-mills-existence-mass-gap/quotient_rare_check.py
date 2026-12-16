"""Combinatorial and scalar checks for quotient-link lifts."""

from itertools import product
from fractions import Fraction as F


def tree(period):
    axes = tuple(range(4))
    sites = list(product(*(range(p) for p in period)))
    n = len(sites)
    edges = {(x, i) for x in sites for i in axes}
    def wrap(x, i):
        return x[i] + 1 == period[i]
    def shift(x, i, delta):
        y = list(x)
        y[i] = (x[i] + delta) % period[i]
        return tuple(y)
    fixed = {(x, i) for x, i in edges if not wrap(x, i)
             and not any(x[i+1:])}
    assert len(fixed) == n - 1
    used = set(fixed)
    faces = set()
    free = set()
    for x, i in sorted(edges - fixed, key=lambda p: (wrap(*p), sum(p[0]))):
        if wrap(x, i):
            js = [j for j in axes if j != i and x[j] > 0]
            if not js:
                free.add((x, i))
                used.add((x, i))
                continue
        else:
            js = [j for j in axes if j > i and x[j] > 0]
        j = max(js)
        y = shift(x, j, -1)
        corners = {(y, i), (x, i), (y, j), (shift(y, i, 1), j)}
        assert corners - used == {(x, i)}
        face = (y, min(i, j), max(i, j))
        assert face not in faces
        faces.add(face)
        used.add((x, i))
    assert len(free) == 4 and len(faces) == 3*n - 3 and used == edges
    return len(faces)


def count():
    steps = sum(tree(p) for p in [(2, 3, 2, 3), (3, 4, 5, 3), (4, 4, 4, 4)])
    print("Triangular plaquette replacements:", steps)
    cases = 0
    for m in range(1, 51):
        for d in range(m+1):
            t = max(0, (m+1)//2-5*d)
            assert 10*(d+t) >= m
            assert F(d+t)-F(m, 40)-F(m, 40) >= F(m, 20)
            cases += 1
    print("Rough-site and deception budgets:", cases)
    cases = 0
    for k in range(2, 26):
        theta = F(1, 8*k)
        for e in [F(1, 16), F(1, 32), F(1, 64)]:
            for active in (0, 1):
                residual = 1+e-F(active, 4)
                assert residual >= F(3, 4)
                assert k*theta*(1+e+residual) <= F(1, 2)
                for a in range(20):
                    for d in range(10):
                        assert abs((a+d)**2-a*a) <= e*a*a+(1+1/e)*d*d
                        cases += 1
    print("Fractional powers and chord controls:", cases)


if __name__ == "__main__":
    count()
