"""Exact scalar twisted box curl moments including self-loops and double edges."""
from itertools import product


def matrix_test(shape, R, twist):
    d = len(shape)
    size = (*shape, R)
    axes = range(d+1)
    sites = list(product(*(range(m) for m in size)))
    edges = [(x, i) for x in sites for i in axes if i == d or x[i]+1 < size[i]]
    ids = {e: j for j, e in enumerate(edges)}
    terms = {}

    def next_vertex(x, i):
        y = list(x)
        y[i] = (x[i]+1) % size[i]
        return tuple(y)

    def holonomy(x, i):
        return twist if i == d and x[i] == R-1 else 1

    for x, i in edges:
        for j in axes:
            if j <= i or (x, j) not in ids:
                continue
            row = [(ids[x, i], 1), (ids[next_vertex(x, i), j], holonomy(x, i)),
                   (ids[next_vertex(x, j), i], -holonomy(x, j)), (ids[x, j], -1)]
            for (a, u), (b, v) in product(row, repeat=2):
                terms[a, b] = terms.get((a, b), 0)+u*v
    first = sum(s for (a, b), s in terms.items() if a == b)
    second = sum(s*s for s in terms.values())
    free = {2: (0, 2), 3: (0, 1, 3)}
    cycle = {(1, 1): (0,), (1, -1): (4,), (2, 1): (0, 4), (2, -1): (2, 2)}
    pairs = [(sum(vals)+lam, sum(t > 0 for t in vals))
             for vals in product(*(free[m] for m in shape))
             for lam in cycle[R, twist]]
    assert first == sum(t*m for t, m in pairs)
    assert second == sum(t*t*m for t, m in pairs)
    assert second != sum(t*t*(m+1) for t, m in pairs)


if __name__ == "__main__":
    checks = 0
    for shape in ((2, 2), (2, 3), (3, 3), (2, 2, 2), (2, 3, 3), (2, 2, 2, 2)):
        for R, twist in product((1, 2), (1, -1)):
            matrix_test(shape, R, twist)
            checks += 1
    print(f"{checks} integer boxes, 48 moments, {checks} rejected extra parallel modes")
