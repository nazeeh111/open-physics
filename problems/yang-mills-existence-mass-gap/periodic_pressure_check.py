"""Exact finite controls for periodic-pressure.tex. Standard library only."""
from fractions import Fraction as F
from itertools import product
from random import Random


def ratio_test():
    """Check diagonal integrals with nonuniform conditionals and zero sections."""
    rng = Random(12610)
    tests = 0
    for n in (2, 3, 5, 8):
        for trial in range(60):
            # p_a fixes at least baseline mass u[b] in each target column.
            u = [F(rng.randint(1, 9)) for _ in range(n)]
            u = [q / sum(u) for q in u]
            d = [F(rng.randrange(10), 10) for _ in range(n)]
            # stochastic rows with small extra diagonal mass
            p = [[(1 - d[a]) * u[b] + d[a] * (a == b)
                  for b in range(n)] for a in range(n)]
            r = [F((trial + i) % 3 != 0) * u[i] * (1 - d[i]) for i in range(n)]
            for a, b in product(range(n), repeat=2):
                assert r[a] * r[b] <= p[a][b] * p[b][a]
                assert 2 * r[a] * r[b] <= r[a] * p[a][b] + r[b] * p[b][a]
                tests += 1
            assert sum(r) <= 1 and all(sum(row) == 1 for row in p)
        # Sharp obstruction when crossed targets are replaced by the original.
        p = [[F(i == j) for j in range(n)] for i in range(n)]
        r = [p[i][i] for i in range(n)]
        assert sum(r) == n and r[0] * r[1] > p[0][1] * p[1][0]
    print(tests, "crossed ratios and four wrong-direction controls passed")


def secant_test():
    """Trace interpolation on a repeated pair of reflected slabs."""
    count = 0
    for v, ratio, extra in product((1, 2, 4), (3, 5, 7), (1, 2, 5)):
        s = ratio * v
        P = extra * s
        weight = F(P * (s-v), s * (P-v))
        assert F(1, 2) <= weight <= 1
        assert weight**4 >= F(1, 16)
        assert weight/P + (1-weight)/v == F(1, s)
        for eigen in ((1,), (1, 1, 3), (0, 2, 4, 5)):
            def tr(t):
                return sum(z ** t for z in eigen)
            assert tr(s) ** (P-v) <= tr(P) ** (s-v) * tr(v) ** (P-s)
            count += 1
    print(count, "exact trace interpolations passed")


def tile_test():
    """Count boundary effects and test the disjoint local relaxations."""
    for q in (2, 4, 6):
        for sheets in (1, 2, 3, 7):
            # One-dimensional projection of the parity coloring.
            for parity in (0, 1):
                n = q * sheets
                ids = [i for i in range(n) if i % 2 == parity]
                for i, j in product(ids, repeat=2):
                    if i != j:
                        assert min(abs(i-j), n-abs(i-j)) >= 2
    # Distinct old and new sets on eight sites. A walk may touch one
    # window, never two. The restrictions double only at the new window.
    windows = ({1, 2}, {5, 6})
    walks = [{i, (i+1) % 8} for i in range(8)]
    tags = [set(i for i in range(8) if s & (1 << i)) for s in range(256)]
    cases = 0
    for j, window in enumerate(windows):
        def passes(S, k):
            return all(len(S & w) <= 1 + any(w & x for x in windows[:k])
                       for w in walks)
        allowed = [S for S in tags if passes(S, j)]
        for a, b in product(allowed, repeat=2):
            c = a.difference(window) | (b & window)
            assert passes(c, j+1)
            cases += 1
    print(cases, "local threshold relaxations and 24 tilings passed")


if __name__ == "__main__":
    ratio_test()
    secant_test()
    tile_test()
