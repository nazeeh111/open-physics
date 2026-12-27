"""Finite regression tests for the separate integer matrix calculation."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import jet_reference as grid
import matrix_reference as ref
from jet_reference import UNIT, ZERO, ONE, Jet, need


def cell(jet, x, y):
    a, u, v, xx, xy, yy, lo, hi = jet.data
    value = a + x*u + y*v + x*x*xx + x*y*xy + y*y*yy
    return (value+lo)/UNIT, (value+hi)/UNIT


def rejected(test):
    try:
        test()
    except ValueError:
        return
    raise ValueError("corrupted or singular input accepted")


def arithmetic():
    rng = Random(70351)

    def draw():
        k = UNIT//80
        return Jet(rng.randint(UNIT//5, 2*UNIT), *(rng.randint(-k, k) for _ in range(5)),
                   -rng.randrange(500), rng.randrange(500))

    total = 0
    for i in range(100):
        a, b = draw(), draw()
        if i % 2:
            a = -a
        if i % 3:
            b = -b
        nodes = list(product([Q(-1), Q(0), Q(1)], repeat=2))
        nodes.append((Q(rng.randrange(-100, 101), 100), Q(rng.randrange(-100, 101), 100)))
        for x, y in nodes:
            for m, n in product(cell(a, x, y), cell(b, x, y)):
                cases = [(a+b, m+n), (a-b, m-n), (grid.raw(a, b), m*n), (a.inverse(), 1/m)]
                for jet, exact in cases:
                    lo, hi = cell(jet, x, y)
                    left, right = jet.enclosure()
                    need(lo <= exact <= hi and left <= exact*UNIT <= right, "containment")
                    total += 1
    need(total == 16000, "arithmetic count")
    rejected(ZERO.inverse)
    rejected(Jet(UNIT, 2*UNIT, 0, 0, 0, 0, 0, 0).inverse)
    rejected(lambda: grid.curves(-ONE, 6))
    rejected(lambda: grid.divide((-10, 8), (0, 1)))
    for p, q in product([(-13, -3), (-2, 1), (0, 0), (5, 8)], [(1, 3), (3, 8)]):
        low, high = grid.divide(p, q)
        values = [Q(a*UNIT, b) for a, b in product(p, q)]
        need(low <= min(values) <= max(values) <= high, "signed division")
    print(total, "interval inclusions, eight signed quotients and four rejected inputs.")


def series():
    for a, b in [(Q(0), Q(0)), (Q(1, 100), Q(3, 8)), (Q(3, 8), Q(1, 100))]:
        s, t = a*a, b*b
        x, z = (grid.fraction(q.numerator, q.denominator) for q in (a, b))
        for n in (0, 1, 4, 9):
            approx = grid.mixed(x, z, n)
            lo, hi = cell(approx, Q(0), Q(0))
            partial = Q(0)
            for k in range(n):
                base = sum((s+t)**(k-i)*t**i for i in range(k+1))
                partial += (base - Q(79, 100)*(k+1)*t**k)/(2*k+3)
            need(lo <= partial and partial + (s+t)**n/(1-s-t) <= hi, "series enclosure")
    print("Twelve series enclosures include the exact partial sum and the geometric remainder.")


def pilots():
    source = ref.matrix_guides.COVER
    ref.matrix_guides.validate_inputs(source)
    heads = ref.matrix_guides.data_headers(source)
    tests = [
        ("B01", 1, (3, 4, 0, 0), "14230", ["876501423"]*6+["876510423"]*3, 197212868),
        ("U01", 1, (2, 4, 4, 4), "42130", ["75261034"]*9, 11720170527),
        ("T01", 2, (5, 0, 0, 54), "1203", ["102534"]*9, 46386659),
    ]
    for group, n, lengths, first, second, expected in tests:
        rows, labels = ref.rows(source, group, heads)
        name = f"r{group}_{n:04d}"
        box, vertices = rows[n-1]
        item = dict(box=box, tree=[[first]*9, second], leaves=1, depth=0)
        result = ref.verify(name, rows[n-1], labels, item, lengths)
        need(result == (1, expected), (name, result))
        bad = dict(item, tree=[["0"*len(first)]*9, second])
        rejected(lambda: ref.verify(name, rows[n-1], labels, bad, lengths))
        data = (box, [[0]*len(row) for row in vertices])
        rejected(lambda: ref.verify(name, data, labels, item, lengths))
        rejected(lambda: ref.verify(name, rows[n-1], labels, dict(item, leaves=2), lengths))
        print(name, "minimum numerator", result[1], "and three invalid inputs rejected.")


if __name__ == "__main__":
    arithmetic()
    series()
    pilots()
