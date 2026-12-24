"""Constructive proof of a uniform bound, separate from the optimizer."""
from fractions import Fraction as Q
from collections import defaultdict
from itertools import chain


def nullvector(cols):
    """An exact dependency among six five-dimensional integer columns."""
    a = [list(map(Q, row)) for row in zip(*cols)]
    pivots = []
    for j in range(len(cols)):
        i = len(pivots)
        pivot = next((r for r in range(i, len(a)) if a[r][j]), None)
        if pivot is None:
            v = [Q(0)]*len(cols)
            v[j] = Q(1)
            for r, p in enumerate(pivots):
                v[p] = -a[r][j]
            return v
        a[i], a[pivot] = a[pivot], a[i]
        a[i] = [t/a[i][j] for t in a[i]]
        for r in range(len(a)):
            if r != i and a[r][j]:
                a[r] = [s-a[r][j]*t for s, t in zip(a[r], a[i])]
        pivots.append(j)
    raise ArithmeticError("missing dependency")


def snap(z, B, levels):
    """Center of a dyadic square, using the Cayley image of the disk center."""
    x, y = z
    a, b = x*x+y*y-B*B, -2*B*x
    d = x*x+(y+B)**2
    side = 1 << levels
    return tuple(min(side-1, (t+d)*side//(2*d)) for t in (a, b))


def split(data, subset, size, audit=False):
    """The labels are rational. Each integral label is frozen permanently."""
    n = len(subset)
    if not 0 <= size <= n:
        raise ValueError("invalid cardinality")
    if size in (0, n):
        return list(subset[:size]), list(subset[size:])
    L = (256*n**3-1).bit_length()
    if data.B < 8 << L:
        raise ArithmeticError("increase --bits for the Cayley mesh")
    p = Q(size, n)
    a = {i: p for i in subset}
    cols, cells = {}, defaultdict(list)
    for i in subset:
        u, v = snap(data.z[i], data.B, L)
        cols[i] = (1, u, v, u*u-v*v, 2*u*v)
        cells[(u, v)].append(i)
    # The cell indices are a common real affine rescaling of both coordinates.
    for level in range(L, -1, -1):
        parents = defaultdict(list)
        for (x, y), entries in sorted(cells.items()):
            old = list(entries) if audit else None
            start = [sum(a[i]*cols[i][j] for i in old) for j in range(5)] if audit else None
            if level == L:
                # All columns in a finest cell coincide. Aggregate them first.
                total = len(entries)*p
                whole = int(total)
                for j, i in enumerate(entries):
                    a[i] = 1 if j < whole else (total-whole if j == whole else 0)
                entries = entries[whole:whole+1] if total > whole else []
            while len(entries) > 5:
                six = [entries.pop() for _ in range(6)]
                v = nullvector([cols[i] for i in six])
                step = min(((1 if t > 0 else 0)-a[i])/t for t, i in zip(v, six) if t)
                for i, t in zip(six, v):
                    a[i] += step*t
                    if 0 < a[i] < 1:
                        entries.append(i)
            if audit:
                if start != [sum(a[i]*cols[i][j] for i in old) for j in range(5)]:
                    raise ArithmeticError("moment drift")
            parents[x//2, y//2].extend(entries)
        cells = parents
    free = list(chain.from_iterable(cells.values()))
    missing = size-sum(x == 1 for x in a.values())
    if sum(a[i] for i in free) != missing:
        raise ArithmeticError("root mass mismatch")
    free.sort(key=lambda i: (-a[i], i))
    for j, i in enumerate(free):
        a[i] = int(j < missing)
    return [i for i in subset if a[i]], [i for i in subset if not a[i]]


def construct(data, k, audit=False):
    if k < 1:
        raise ValueError("expected at least one thread")
    sizes = [data.n//k + (j < data.n % k) for j in range(k)]

    def rec(indices, targets):
        if len(targets) == 1:
            return [indices]
        j = len(targets)//2
        left, right = split(data, indices, sum(targets[:j]), audit)
        return rec(left, targets[:j])+rec(right, targets[j:])
    return rec(list(range(data.n)), sizes)
