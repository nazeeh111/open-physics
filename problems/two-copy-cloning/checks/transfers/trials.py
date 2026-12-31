"""Optional NumPy search tests on fresh rational rotations. No files are written."""

from fractions import Fraction
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from exact import GAMMA, ZERO, eye, matrix, need, show, sign
from transfer import CHARGE, Table, price_bound, witness
from propose import propose


def problem(n, seed):
    rng = random.Random(seed)
    a = [[0]*n for _ in range(n)]
    b = [[0]*n for _ in range(n)]
    a[0][0] = 1
    for i in range(1, n):
        (b if i % 2 else a)[i][i] = rng.choice([-3, -2, -1, 0, 1, 2])
    u = eye(n)
    if n > 1:
        for _ in range(2*n):
            i, j = rng.sample(range(n), 2)
            for k in range(n):
                x, y = u[i][k], u[j][k]
                u[i][k], u[j][k] = (3*x+4*y)/5, (3*y-4*x)/5
    return {"X0": a, "X1": b, "U": [[str(Fraction(x.a, x.d)) for x in row] for row in u]}


def run():
    count = commute = covered = 0
    worst = ZERO
    for n in (1, 2, 3, 4, 5, 6):
        for i in range(4):
            obj = problem(n, 300*n+i)
            tab = Table(obj)
            cert = propose(obj, tab, 125)
            high = price_bound(tab, matrix(cert["price"], n, n))
            low, corrected = witness(tab, [matrix(g, n, n) for g in cert["rows"]])
            gap = (high-low)/tab.N
            need(sign(gap) >= 0, "inverted bounds")
            if sign(gap-worst) > 0:
                worst = gap
            if tab.commutes:
                commute += 1
                need(sign(tab.budget-GAMMA*low-2*CHARGE*tab.exact_mismatch()) >= 0,
                     "conflict with proved bound")
            if sign(tab.budget-GAMMA*high) >= 0:
                covered += 1
                need(sign(corrected) >= 0, "conflict with price")
            count += 1
    print(count, "exact replays.", commute, "commuting.", covered, "price proofs.")
    print("Widest interval divided by N", show(worst))


if __name__ == "__main__":
    run()
