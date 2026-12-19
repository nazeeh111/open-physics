#!/usr/bin/env python3
"""The signed diagonal contribution in the extended variational bound."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
OLD = run_path(str(HERE.parents[1] / "checks/diagonal.py"))
BASE = run_path(str(HERE / "ledger.py"))
check = BASE['CHECK']
SHA = "2b475c3563d682a8179e2b5569867fdb1916aba9b748eb4140566d19b35caed0"
ORDERS = (1572, 1850, 1902, 474, 376, 34)
FEES = (-13153856250825160653662208, 15656107163305903263590400)


def data(doc):
    adj = OLD["read"](HERE / 'debits.json.gz', SHA)
    out = []
    for (desc, f), part, n in zip(doc["squares"], adj, ORDERS, strict=True):
        check(len(desc) == len(f) == len(part) == n, 'height')
        check(all(len(r) == n for r in f), 'width')
        for z, k in part:
            check(type(z) is type(k) is int and 0 < k <= 65536 and
                  -(1 << 63) < z < (1 << 63), 'diagonal parameters')
        out.append((desc, f, part))
    return out


def by_orbit(blocks):
    # Direct expansion of the six diagonal changes, without the frame identity.
    v = BASE['WORDS']
    ledger = Counter()
    for desc, _, part in blocks:
        for (u, i, j), (z, k) in zip(desc, part, strict=True):
            left = v['checked_row'](u)
            for right, w in v['relative_orbit'](left, i, j, i, j):
                tag, sign = v['entry'](left, right)
                if sign:
                    ledger[tag] += 4*z*k*sign*w
    nonzero = {k: x for k, x in ledger.items() if x}
    check(nonzero == {(i, i, (), ()): f for i, f in enumerate(FEES)},
          'signed diagonal identity')
    return FEES


def by_frame(blocks):
    # Use the product identity for the two six-element axis sums.
    classes = (0, 1, 1, 2)
    accum = defaultdict(Counter)
    for desc, _, part in blocks:
        for ((row, i, j), (z, k)) in zip(desc, part, strict=True):
            key = BASE['WORDS']['checked_row'](row)
            a = z*k
            if classes[i] != classes[j]:
                check(a % 2 == 0, 'unequal types')
                a //= 2
                accum[OLD['switched'](key)][j, i] += a
            accum[key][i, j] += a
    check(len(accum) == ORDERS[0], 'distinct representatives')
    total = [0, 0]
    c = OLD['axis_frame']()
    for (x, a, b), co in accum.items():
        def allowed(d):
            unique = {(k//d) % 4 for k in a+b} - {0}
            if len(unique) < 2:
                check(not unique or unique == {1}, 'canonical axis')
                return (0, 1) if unique else (0,)
            return range(4)

        u = co[0, 0]
        for i in allowed(4):
            for j in allowed(1):
                check(co[i, j] == u*c[i]*c[j], 'factorization')
        total[int(x in (1, 2))] += 4*36**2*u
    check(tuple(total) == FEES, 'frame totals')
    return tuple(total)


def verify(doc, reverse=False):
    blocks = data(doc)
    a, b = by_frame(blocks), by_orbit(blocks)
    check(a == b, 'diagonal cross-check')
    print('Signed diagonal totals', *a, flush=True)
    OLD['positive'](blocks, reverse)
    return a


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--reverse', action='store_true', help='also check reverse elimination')
    verify(BASE['read_source'](), p.parse_args().reverse)
