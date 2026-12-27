"""Exact finite checks for Parity agreement in two-copy quantum cloning.

Python 3.10+ and the standard library. Use the sibling readouts.py
for the earlier coefficient table and arithmetic in the cubic field.
"""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from readouts import ONE, S, ZERO, integer_bound, records, require, t, w

BIT = range(2)


def bounds(path):
    table = records(path.read_text())[0]
    scale = table["unit"]
    require(scale == 10**10, "scale")
    count, end, mixed = integer_bound(table)
    require((count, end, mixed) == (112, 51972456640, 51972456728), "old bounds")
    a, b, c, d = table["P"]
    potentials = [a, b, -b, -a, c, d, -d, -c]

    def transfer(i, j):
        if j < 2:
            return table["E"][i][j]
        if j < 4:
            return table["Y"][i % 4][3 - j]
        return 0

    def fee(i, j):
        return 4 * (transfer(i, j) + transfer(j, i) - potentials[i] - potentials[j])

    costs = {(i, j): fee(i, j) for i, j in product(range(8), repeat=2) if (i ^ j) & 1}
    worst = max(costs.values())
    require(len(costs) == 32 and worst == 51544024892, "unequal labels")
    require({k for k in costs if costs[k] == worst} == {(0, 3), (3, 0)}, "contacts")
    debit = Q(mixed - worst, 4 * scale)
    require(debit == Q("0.0107107959"), "debit")
    s = Q("5.197042")
    require((10**6 * S - 5197042).sign() > 0 and (5198 - 1000 * S).sign() > 0, "root")
    require(Q("0.524") < (s - 1)**2 / (16 + (s - 1)**2), "lower mass")
    require(16 / (16 + (s - 2)**2) < Q("0.611"), "upper mass")
    require(2600 * 89**2 + 21 * Q(13, 5) + 6 < 21000000, "uniform constant")
    high = 4 + (Q("0.389") * end + Q("0.611") * mixed) / scale
    require(high / 16 < Q("0.57482785434"), "score")
    threshold = (Q(mixed, scale) - s) / (4 * Q("0.524") * debit)
    require(threshold < Q("0.0091"), "conditional parity")
    print("Checked all 32 unequal labels, both mass bounds and both conclusions.")
    print("Upper endpoints for the score and error", high / 16, threshold)


def address(wire, bit, free):
    """The tested wire is numbered zero or one."""
    if free < 2:
        first, other, private = (bit, free, free)
    elif free == 2:
        first, other, private = (1 - bit, bit, 1 - bit)
    else:
        first, other, private = (bit, bit, 1 - bit)
    return (first, other, private) if wire == 0 else (other, first, private)


def groups(f):
    """List the four equal-sum positions for each fixed pair of unused labels."""
    if f in (0, 3):
        for flag, private in product(BIT, repeat=2):
            for other in product(BIT, repeat=4):
                rows = []
                for i, j in product(BIT, repeat=2):
                    tested = (flag, i, j ^ flag, private)
                    x, y = (tested, other) if f == 0 else (other, tested)
                    rows.append((i, j, x, y))
                yield rows
    else:
        for left, right in product(BIT, repeat=2):
            for a, b in product(range(4), repeat=2):
                rows = []
                for i, j in product(BIT, repeat=2):
                    u = address(0, i, a) if f == 1 else address(1, j ^ left, a)
                    v = address(1, j ^ right, b) if f == 1 else address(0, i, b)
                    rows.append((i, j, (left, *u), (right, *v)))
                yield rows


def game():
    # Use amplitudes in ratio 1 to 2 on correlated flags. The omitted
    # common scalar in the unnormalized sum is the Bell factor 1/2.
    basis = list(product(BIT, repeat=4))
    keys = list(product(BIT, BIT, basis, basis))
    empty = dict.fromkeys(keys, ZERO)
    terms = [empty.copy() for _ in range(4)]
    bit = {}
    for flag, wire in product(BIT, repeat=2):
        for i, a in product(BIT, range(4)):
            z = (flag, *address(wire, i, a))
            require((wire, z) not in bit, "permutation")
            bit[wire, z] = i ^ (flag * wire)
    require(len(bit) == 32, "full maps")
    for flag in BIT:
        shared = (flag, 0, 0, 0)
        require((bit[0, shared], bit[1, shared]) == (0, flag), "sign")
        require(len({shared[1:], address(0, 1, 0), address(1, 1, 0)}) == 3, "companions")
        for i, j in product(BIT, repeat=2):
            r = (i, j ^ flag)
            for z in BIT:
                a = (flag, *r, z)
                b = (flag, z, z, z)
                terms[0][i, j, a, b] = (1 + flag) * w
                terms[3][i, j, b, a] = (1 + flag) * w
            for m, k in product(BIT, range(3)):
                a = (flag, *address(m, r[m], k))
                b = (flag, *address(1 - m, r[1 - m], k))
                terms[1 + m][i, j, a, b] = (1 + flag) * (t if k == 2 else ONE)

    state = {key: sum(v[key] for v in terms) for key in keys}
    norm = sum(x * x for x in state.values())
    require(norm.sign() > 0, "nonzero state")
    total = ZERO
    for f in range(4):
        accepted = empty.copy()
        tuples = list(groups(f))
        require(len(tuples) == 64 and len({k for row in tuples for k in row}) == 256, "Bell columns")
        for row in tuples:
            z = sum(state[k] for k in row) / 4
            for k in row:
                accepted[k] = z
        require(all(4 * accepted[k] == (4 + S) * terms[f][k] for k in keys), "eigenvector")
        total += sum(z * z for z in accepted.values())
        if f in (1, 2):
            m = f - 1
            bad = sum(z * z for (i, j, a, b), z in accepted.items()
                      if i ^ j ^ bit[1 - m, a] ^ bit[m, b])
            require(bad == ZERO, "parity on the accepted component")
    require(total / (4 * norm) == (4 + S) / 16, "mean success probability")
    print("Checked 1024 coordinates on all four questions, both flags and zero error.")


if __name__ == "__main__":
    bounds(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE.parent / "paper" / "readouts.tex")
    game()
