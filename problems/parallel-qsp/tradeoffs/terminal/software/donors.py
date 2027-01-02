"""Exact checks of the compensated transfer and its pooled rounding."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product


def require(flag, why):
    if not flag:
        raise ArithmeticError(why)


def margin():
    checked = 0
    worst = 1
    for d in range(2, 151):
        for h in range(1, d):
            # a=h/d. All maxima and minima have linear pieces.
            a = Q(h, d)
            m = max(1, (2 * d + 3 * h) // (6 * h))
            u = Q(d, 3 * h) - m
            cuts = [Q(0), a, Q(1)]
            if a * m < 1:
                cuts.append(a * m)

            def f(s, m=m, a=a):
                return s - m * min(s, a)

            gain = min((1 - s) / 3 + f(s) for s in cuts)
            loss = max(max(0, f(s)) - 2 * s / 3 for s in cuts)
            require(loss == a * max(0, u), "donor loss")
            require(gain == a * (u + Q(2, 3)), "tail gain")
            require(gain - 2 * loss == a * (Q(2, 3) - abs(u)) > 0, "strict margin")
            worst = min(worst, gain - 2 * loss)
            checked += 1
    print(f"{checked} exact radius tests, minimum net saving {worst}")


def hinge():
    count = 0
    for a in [Q(1, 64), Q(1, 8), Q(1, 4), Q(2, 5), Q(1, 2), Q(17, 18)]:
        for m in (1, 2, 11, 22):
            for v in [Q(k, 8) for k in range(27)]:
                for s in [Q(k, 32) for k in range(33)] + [a]:
                    f = s - m * min(s, a)
                    donor = max(0, f)
                    receiver = -f + s * max(0, 2 - v)
                    # If available, a root is always moved.
                    require(donor >= f and receiver >= -f, "terminal root available")
                    if v >= 2:
                        require(receiver == -f, "hinge tight")
                    if v.numerator // v.denominator < 1:
                        # If unavailable use a reference unit instead.
                        require(donor >= -m * min(s, a), "absent donor")
                        require(receiver >= m * min(s, a), "absent terminal")
                    count += 1
    print(f"{count} exact hinge tests with and without a terminal root")


def round_matrix(start, denominator):
    """Round a matrix by crossing a fractional alternating cycle."""
    rows, cols = len(start), len(start[0])
    x = [list(t) for t in start]
    while True:
        adjacency = [[] for _ in range(rows + cols)]
        for i in range(rows):
            for j in range(cols):
                if x[i][j] % denominator:
                    adjacency[i].append(j + rows)
                    adjacency[j + rows].append(i)
        if not any(adjacency):
            return tuple(tuple(row) for row in x)
        require(all(len(a) != 1 for a in adjacency), "row or column not integral")
        path = [next(i for i, a in enumerate(adjacency) if a)]
        while True:
            w = next(j for j in adjacency[path[-1]] if len(path) < 2 or j != path[-2])
            if w in path:
                path = path[path.index(w) :]
                break
            path.append(w)
        edges = []
        for i, j in zip(path, path[1:] + path[:1]):
            edges.append((min(i, j), max(i, j) - rows))
        step = min(
            denominator - x[i][j] % denominator if k % 2 else x[i][j] % denominator
            for k, (i, j) in enumerate(edges)
        )
        for k, (i, j) in enumerate(edges):
            x[i][j] += step if k % 2 else -step


def check_matrix(X, d):
    Y = round_matrix(X, d)
    require([sum(r) for r in Y] == [sum(r) for r in X], "class totals changed")
    require(
        [sum(r) for r in zip(*Y)] == [sum(r) for r in zip(*X)], "group totals changed"
    )
    for before, after in zip(X, Y):
        for x, y in zip(before, after):
            require(
                y % d == 0 and (x // d) * d <= y <= -(-x // d) * d, "floor or ceiling"
            )


def transport():
    # The residual rows at each end and off both ends are the three rows.
    # A 3x3 residue matrix with row and column sums divisible by d has
    # four free entries, determining the last row and column modulo d.
    counts = Counter()
    for d in range(2, 15):
        for p, q, r, s in product(range(d), repeat=4):
            X = (
                (p, q, (-p - q) % d),
                (r, s, (-r - s) % d),
                ((-p - r) % d, (-q - s) % d, (p + q + r + s) % d),
            )
            check_matrix(X, d)
            counts[d] += 1
    require(all(n == d**4 for d, n in counts.items()), "matrix count")
    print(
        f"{sum(counts.values())} full 3 by 3 fractional residue patterns through denominator 14"
    )


if __name__ == "__main__":
    margin()
    hinge()
    transport()
