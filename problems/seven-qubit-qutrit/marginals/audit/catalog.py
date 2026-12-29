"""Recover the exceptional signatures with sign coordinates and a modular rank witness."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd
from pathlib import Path

P = 1009
PAIRS = list(combinations(range(8), 2))
VALUES = [tuple((-1)**((x >> a ^ x >> b) & 1) for a, b in PAIRS)
          for x in range(128)]


def insist(t):
    if not t:
        raise ArithmeticError("invalid table of sign facets")


def recover(vs):
    """Fix constant 1. The rank of the columns is witnessed modulo 1009."""
    piv = {}
    for k in vs:
        v = [e % P for e in (*VALUES[k], -1)]
        for j in range(28):
            if v[j] == 0:
                continue
            if j not in piv:
                inv = pow(v[j], -1, P)
                piv[j] = [x*inv % P for x in v]
                break
            v = [(x-v[j]*y) % P for x, y in zip(v, piv[j])]
    insist(len(piv) == 28)
    sol = [0]*28
    for j in reversed(range(28)):
        sol[j] = (piv[j][-1]-sum(x*y for x, y in zip(piv[j], sol))) % P
    # The table needs only small integers. Check the proposed lift over Z.
    for s in range(1, 128):
        a = [((x*s+504) % P)-504 for x in sol]
        if max(map(abs, a)) > 64:
            continue
        vals = [s + sum(x*y for x, y in zip(a, row)) for row in VALUES]
        if min(vals) == 0 and {i for i, y in enumerate(vals) if y == 0} == vs:
            insist(gcd(s, *a) == 1)
            return s, a
    raise ArithmeticError("no supporting form")


def run(folder):
    signatures = set()
    small = Counter()
    large = []
    for line in (folder / "roots.txt").read_text("ascii").splitlines():
        v = {j for j in range(128) if int(line, 16) >> j & 1}
        s, a = recover(v)
        signatures.add((len(v), tuple(sorted(abs(x) for x in a))))
        risk = Fraction(sum(x*x for x in a), s*s)
        if risk <= Fraction(41, 24):
            large.append(risk)
            continue
        # Factor outer products using only products on triangles.
        h = {frozenset(p): c for p, c in zip(PAIRS, a)}
        u = sorted({i for p, c in zip(PAIRS, a) if c for i in p})
        b = [0]*8
        for i in u:
            j, k = [z for z in u if i != z][:2]
            d = Fraction(h[frozenset([i, j])] * h[frozenset([i, k])],
                         h[frozenset([j, k])])
            insist(d in (1, 4))
            b[i] = 1 if d == 1 else 2
            if i != u[0] and h[frozenset([i, u[0]])] < 0:
                b[i] *= -1
        insist([b[i]*b[j] for i, j in PAIRS] == a)
        insist(sum(y*y for y in b) == 2*s+1)
        small[(len(u), max(map(abs, b)), sum(y*y for y in b))] += 1
    insist(len(signatures) == 147 and len(large) == 140 and max(large) == Fraction(41, 24))
    insist(small == Counter([(8, 2, 17), (7, 2, 13), (8, 2, 11), (6, 2, 9),
                             (7, 1, 7), (5, 1, 5), (3, 1, 3)]))
    print("Independent sign-coordinate check passed for all 147 root sets.", flush=True)


if __name__ == "__main__":
    run(Path(__file__).resolve().parents[1] / "data")
