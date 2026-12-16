"""Coboundary and periodic homotopy controls in four dimensions."""
from itertools import combinations
import random


def step(x, i, n=1):
    y = list(x)
    y[i] = (y[i] + n) % period[i]
    return tuple(y)


def add(d, key, v):
    d[key] = (d.get(key, 0) + v) % modulus
    if not d[key]:
        del d[key]


def boundary(q):
    out = {}
    for (x, i, j), v in q.items():
        add(out, (x, i), v)
        add(out, (step(x, i), j), v)
        add(out, (step(x, j), i), -v)
        add(out, (x, j), -v)
    return out


def project(j, d, r):
    out, squares = {}, {}
    left, lengths = {}, {}
    n = period[d]
    assert sum(r) == n
    start = rand.randrange(n)
    for width in r:
        for a in range(width):
            left[(start + a) % n] = a
        lengths[(start + width - 1) % n] = width
        start += width
    for (x, i), coeff in j.items():
        a = left[x[d]]
        y = step(x, d, -a)
        if i == d:
            for l in range(lengths.get(x[d], 0)):
                add(out, (step(y, i, l), i), coeff)
        else:
            add(out, (y, i), coeff)
            for l in range(a):
                z = step(y, d, l)
                add(squares, (z, min(i, d), max(i, d)), coeff if d < i else -coeff)
    lhs = j.copy()
    for e, v in out.items():
        add(lhs, e, -v)
    assert boundary(squares) == lhs
    return out


def winding(j):
    return tuple(sum(c for (x, d), c in j.items() if d == i and x[i] == 0)
                 % modulus for i in range(4))


rand = random.Random(25769145)
widths = [[2, 3, 3], [2, 4, 3], [3, 3, 4], [3, 4, 4]]
period = list(map(sum, widths))
ncheck = 0
for modulus in [2, 3, 4, 5, 8]:
    for _ in range(32):
        start = tuple(rand.randrange(n) for n in period)
        d, b = rand.choice(list(combinations(range(4), 2)))
        h = {}
        for k in range(period[d]):
            add(h, (step(start, d, k), d), 1)
        assert winding(h)[d] == 1
        for i in range(4):
            h = project(h, i, widths[i])
            assert winding(h)[d] == 1
            ncheck += 1
        cylinder = {(step(step(start, d, k), b, l), d, b): 1
                    for k in range(period[d]) for l in range(period[b] // 2)}
        j = boundary(cylinder)
        assert winding(j) == (0, 0, 0, 0)
        assert len(j) == 2 * period[d]
        for i in range(4):
            j = project(j, i, widths[i])
            assert winding(j) == (0, 0, 0, 0)
            ncheck += 1
        q = {}
        for _ in range(50):
            k, l = rand.sample(range(4), 2)
            x = tuple(rand.randrange(n) for n in period)
            add(q, (x, k, l), rand.randint(1, modulus - 1))
        j = boundary(q)
        for i in range(4):
            j = project(j, i, widths[i])
            assert winding(j) == (0, 0, 0, 0)
            ncheck += 1
print(ncheck, "signed square-sweep checks on uneven tori, with winding and joint filling.")
