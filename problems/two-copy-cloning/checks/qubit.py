"""Rational verification of one- and two-sided private dimension comparisons.

With Python 3.11 or newer run python3 -IB qubit.py. The certificate is
qubit.json.gz beside this file. No solver is needed. Price units are 10^-7.
"""
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import gzip
import json

if not __debug__:
    raise SystemExit("Use Python without -O")

B = (0, 1)
I = tuple(range(4))
FN = tuple(word for word in product(B, repeat=4) if sum(word) == 2)
L = 10**7
SMALL = 51264000
BIG = 51568000
DIGEST = "6a510b99804c12a608797432e2b03e4d18f138f8f0f0c2aedba2adcfc32606c6"


def orbit(f, g):
    # Simultaneous translations of the bit names and exchange of positions.
    result = set()
    for h in I:
        a, b = divmod(h, 2)
        u = tuple(f[x ^ h] ^ a for x in I)
        v = tuple(g[x ^ h] ^ b for x in I)
        order = (0, 2, 1, 3)
        result.add((u, v))
        result.add((tuple(v[i] for i in order), tuple(u[i] for i in order)))
    return result


def charges(f, g, raw, fixed=None):
    # Keys are challenge, referee address, Alice address, Bob address, Bob bits.
    # The ascending pairs of accepting challenges follow the four address keys.
    assert all(type(x) is int and x > 0 for x in raw)
    it = iter(raw)
    out = {}
    for ij, x, y in product(I, repeat=3):
        i, j = divmod(ij, 2)
        options = I if fixed is None else [2*fixed[0][y] + fixed[1][y]]
        for lane in options:
            b, d = divmod(lane, 2)
            cond = [x == ij, f[x] == i and d == j, g[x] == j and b == i, y == ij]
            winners = [k for k in I if cond[k]]
            tail = (ij, x, y, lane)
            for k in winners:
                out[k, *tail] = 0
            for k, m in combinations(winners, 2):
                a = next(it)
                c = (L*L+a-1)//a
                assert a*c >= L*L
                out[k, *tail] += a
                out[m, *tail] += c
    assert next(it, None) is None
    return out


def variance_test(costs, f, g, w, box, cap):
    assert len(w) == 6 and all(type(x) is int for x in w)
    for y, lane in product(I, repeat=2):
        assert sum(costs[0, ij, ij, y, lane] for ij in I) <= cap
    for x in I:
        assert sum(max(costs[3, ij, x, ij, lane] for lane in I) for ij in I) <= cap

    for k, fn in enumerate([f, g], start=1):
        v, r, s = w[3*k-3:3*k]
        lo, hi = box[2*k-2:2*k]
        for j, y, bit in product(B, I, B):
            sign = 1-2*j
            h = cap + 2*sign*v
            z = [2*sign*r, 2*sign*s]
            for i in B:
                ij = 2*i+j if k == 1 else 2*j+i
                lane = 2*bit+j if k == 1 else 2*j+bit
                u, v1 = [costs[k, ij, x, y, lane] for x in I if fn[x] == i]
                h -= u+v1
                z[i] -= u-v1
            assert h > 0
            for arg in (lo, hi):
                assert h*h > z[0]**2 + z[1]**2 + 2*arg*z[0]*z[1]


def covering(boxes):
    for a, b, c, d in boxes:
        assert -1 <= a < b <= 1 and -1 <= c < d <= 1
    # Closed boxes meeting on their boundaries.
    assert sum((b-a)*(d-c) for a, b, c, d in boxes) == 4
    for (a, b, c, d), (e, f, g, h) in combinations(boxes, 2):
        assert b <= e or f <= a or d <= g or h <= c


def opposite(f, g, u, v, w, raw):
    costs = charges(f, g, raw, (u, v))
    assert len(w) == 16 and all(type(x) is int for x in w)
    for h in I:
        assert sum(costs[0, i, i, h, 2*u[h]+v[h]] for i in I) < SMALL
        assert sum(costs[3, i, h, i, 2*u[i]+v[i]] for i in I) < SMALL
    for k, A, D in [(1, f, v), (2, g, u)]:
        t = (k-1)*8
        for x, y in product(I, repeat=2):
            i, j = A[x], D[y]
            ij = 2*i+j if k == 1 else 2*j+i
            rhs = SMALL//4 + (1-2*j)*w[t+x] + (1-2*i)*w[t+4+y]
            assert costs[k, ij, x, y, 2*u[y]+v[y]] < rhs


def verify(data):
    boxes = defaultdict(list)
    count = 0
    for i, j, a, b, c, d, w, raw in data["angles"]:
        assert i in range(6) and j in range(6)
        box = tuple(map(Q, [a, b, c, d]))
        boxes[i, j].append(box)
        f, g = FN[i], FN[j]
        costs = charges(f, g, raw)
        cap = BIG - 111 if (i, j) == (2, 2) else SMALL - 6245
        variance_test(costs, f, g, w, box, cap)
        count += len(raw)
    complete = set()
    for (i, j), family in boxes.items():
        covering(family)
        classes = orbit(FN[i], FN[j])
        assert complete.isdisjoint(classes)
        assert ((i, j) == (2, 2)) == ((FN[2], FN[2]) in classes)
        complete.update(classes)
    assert complete == set(product(FN, repeat=2))
    assert len(boxes) == 11 and len(data["angles"]) == 366
    print(len(complete), "readout pairs,", len(boxes), "classes,", count, "edge prices")
    print(len(boxes[2, 2]), "parity rectangles and 10 other squares verified")
    pending = {(2, 3), (3, 2), (3, 3)}
    for i, j, w, raw in data["opposite"]:
        pending.remove((i, j))
        opposite(FN[2], FN[2], FN[i], FN[j], w, raw)
    assert not pending
    print("Three distinct parity assignments verified")
    assert Q(4*L+BIG-111, 16*L) == Q("0.57229930625")
    assert Q(4*L+SMALL-6245, 16*L) == Q("0.57036096875")
    print("Upper scores 0.57229930625 and 0.57036096875 (nonparity)")
    assert Q(4*L+SMALL, 16*L) == Q("0.5704")
    assert Q(4*L+BIG, 16*L) == Q("0.5723")


def read():
    raw = gzip.decompress(Path(__file__).with_suffix(".json.gz").read_bytes())
    assert sha256(raw).hexdigest() == DIGEST
    return json.loads(raw)


if __name__ == "__main__":
    verify(read())
