"""Small integer proof of the exchange costs in the plateau test.

The auxiliary six-rung ring gives a bound for any larger even ring by
reflection. This calculation uses no experimental Hamiltonian parameters.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations


# label penalty (twice z), pair reward enabled, ground cost ceiling
# in thousandths of a leg exchange per rung. Rounded outwards.
SUPPORT = ((1, False, 622), (2, False, 419), (3, False, 295),
           (4, False, 221), (2, True, 543))


@lru_cache(maxsize=1)
def _basis():
    n = 6
    states = [sum(1 << j for j in c) for c in combinations(range(2*n), n)]
    index = {a: i for i, a in enumerate(states)}
    # V = sum_leg S_i.S_j, Q_i projects onto rung triplets.
    # Exchange in the spin basis is swap/2 - 1/4. Q_i = (I + swap)/2.
    # Return V, Q and Q_i Q_{i+1}, respectively in units 1/2, 1/2 and 1/4.
    cells = []
    for word in states:
        def swap(i, j):
            return (((word >> i) ^ (word >> j)) & 1)*((1 << i) | (1 << j))

        legs, sites, neighbors = {}, {}, {}
        def add(d, mask, count=1):
            i = index[word ^ mask]
            d[i] = d.get(i, 0)+count

        add(legs, 0, -n)
        rung = [swap(j, j+1) for j in range(0, 2*n, 2)]
        for i, u in enumerate(rung):
            j = (i+1) % n
            v = rung[j]
            for s in (0, 1):
                add(legs, swap(2*i+s, 2*j+s))
            for a in (0, u):
                add(sites, a)
                for b in (0, v):
                    add(neighbors, a ^ b)
        cells.append((legs, sites, neighbors))
    # Marshall sign on one color of the bipartite spin ladder.
    mask = sum(1 << (2*i+(i % 2)) for i in range(n))
    sign = tuple((-1)**((state & mask).bit_count()) for state in states)
    return cells, sign


def _matrix(twice_z, reward):
    """Rows of shift*I - 8 U H U, with diagonal shift chosen nonnegative."""
    rows = []
    cells, sign = _basis()
    for i, (legs, sites, neighbors) in enumerate(cells):
        row = {}
        for j in legs.keys() | sites.keys() | neighbors.keys():
            a = 4*legs.get(j, 0)+2*twice_z*sites.get(j, 0)-reward*neighbors.get(j, 0)
            a *= -sign[i]*sign[j]
            if i != j and a < 0:
                raise ArithmeticError("invalid Marshall sign")
            if a:
                row[j] = a
        rows.append(row)
    shift = 1-min(row.get(i, 0) for i, row in enumerate(rows))
    for i, row in enumerate(rows):
        row[i] = row.get(i, 0)+shift
    return [tuple(row.items()) for row in rows], shift


@lru_cache(maxsize=8)
def verify_row(twice_z, reward, cost):
    rows, shift = _matrix(twice_z, reward)
    x = [1]*len(rows)
    # Search only for a positive test vector. The componentwise test
    # below, with no precision or convergence premise, proves the bound.
    for step in range(1, 501):
        y = [sum(a*x[j] for j, a in row) for row in rows]
        if step % 4 == 0 and all((1000*shift+48*cost)*a >= 1000*b
                                 for a, b in zip(x, y, strict=True)):
            if min(x) <= 0:
                raise ArithmeticError("nonpositive weight")
            return len(x), step
        bits = max(0, max(y).bit_length()-112)
        x = [max(1, b >> bits) for b in y] if bits else y
    raise ArithmeticError("exchange bound unverified")


@lru_cache(maxsize=2)
def lines(reward):
    result = []
    for twice_z, use, cost in SUPPORT:
        if reward == use:
            verify_row(twice_z, use, cost)
            result.append((Q(twice_z, 2), Q(cost, 1000)))
    return tuple(result)
