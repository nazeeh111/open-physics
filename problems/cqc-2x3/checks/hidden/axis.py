"""Verify all 101 choices of the third coordinate in the online example."""
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from controls import (Ball, MUB, Q, R, add, kron, mat, pair, qubit, require, shannon, times, tr)


def probabilities(k):
    p, a, b, c, e = (F(i, 1000) for i in (460, 310, 720, 490, k))
    state = add(times(p/2, kron(qubit(a, 0, b), Q[0])),
                times(p/2, kron(qubit(b, 0, a), R[0])),
                times((1-p)/2, kron(qubit(c, e, c), add(Q[1], R[1]))))
    return tuple(tuple(tr(mat(state, kron(s, m))) for s in w for m in t)
                 for t in (Q, R) for w in MUB)


def information(cells):
    first = [sum(cells[:3]), sum(cells[3:])]
    second = [cells[i]+cells[i+3] for i in range(3)]
    return shannon(first)+shannon(second)-shannon(cells)


def example(k, start, end):
    # Only the last Pauli coordinate varies. Each joint probability
    # is affine in k, so the two endpoint tables determine every table.
    tables = [tuple(((100-k)*r+k*s)/100 for r, s in zip(u, v))
              for u, v in zip(start, end)]
    xq, yq, zq, xr, yr, zr = map(information, tables)
    m, crossed, third = xr+zq, xq+zr, yq+yr
    if k == 0:
        for j in (1, 4):
            require(tables[j][:3] == tables[j][3:], "uniform conditional Y law")
        require(third.l <= 0 <= third.h, "zero Y mean on every component")
        third = Ball(F(0), F(0))
    r = crossed.ratio(m)
    t = third.ratio(m)
    require(F(7248223026, 10**10) < r.l <= r.h < F(7248223027, 10**10), "crossed ratio")
    require(t.h < F(2, 25) if k < 88 else t.l > F(2, 25), "third axis test")
    first = F(23, 54)*third-F(381, 11242)*m
    second = F(4269, 22258)*crossed+F(323, 718)*third-F(73, 525)*m
    require(first.h < second.l, "stronger of the two bounds")
    require(second.h < 0 if k < 3 else second.l > 0, "combined test")
    if k in (0, 2, 3, 40, 87, 88, 100):
        print(k, "Y0/M", t, "lower bound", second)


if __name__ == "__main__":
    pair(Q, R)
    for j in range(3):
        pair(MUB[j], MUB[(j+1) % 3])
    print("Intervals in units of 10^-10. The lower bound on the gap is in bits.")
    start, end = probabilities(0), probabilities(100)
    for j in (0, 2, 3, 5):
        require(start[j] == end[j], "fixed X and Z tables")
    for i in range(101):
        example(i, start, end)
    print("All 101 settings passed.")
