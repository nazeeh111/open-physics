#!/usr/bin/env python3
"""An alternative bound by finite rotations and a physical Gram expansion.

Run after direct.py or bound.py. This check takes the signed ledger,
the diagonal comparison and the lower input cost as data. It does not
read the list of 445 coefficients, or the five small-coefficient sums.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
L = run_path(str(HERE / "ledger.py"))
P = run_path(str(HERE / "debits.py"))
C = run_path(str(HERE / "correction.py"))
V = C["PHASE"]


def reduce_finite(tags, raw, python):
    pos = {v: j for j, v in enumerate(tags)}
    assert len(pos) == len(tags)
    relations = {}
    for _, vec in V['finite_rows'](tags, pos, python):
        while vec:
            h = max(vec)
            k = vec.pop(h)
            if h not in relations:
                relations[h] = {i: -v//k if type(k) is type(v) is int and v % k == 0
                                 else -F(v, k) for i, v in vec.items()}
                break
            for i, z in relations[h].items():
                vec[i] = vec.get(i, 0)+k*z
                if vec[i] == 0:
                    del vec[i]
    assert len(relations) == 244242
    print("Finite pivots", len(relations), flush=True)
    values = L["validate"](raw)
    for k in sorted(relations, reverse=True):
        c = values[k]
        for i, v in relations[k].items():
            values[i] += c*v
        values[k] = 0
    return Counter({k: v for k, v in zip(tags, values, strict=True) if v})


def compare(out, doc):
    diag = [(i, i, (), ()) for i in range(2)]
    first = tuple(out.pop(u) for u in diag)
    residual = sum(map(abs, out.values()))
    basic = (7*first[0]+9*(first[1]+residual))*F(1, 128*10**30)
    assert first == L["DIAG"] and residual == 28566112610938498864195128
    assert first[0] <= first[1] and basic < F(5749, 10000)
    print("Finite diagonal and residual", *first, residual, flush=True)
    print("First bound", basic, flush=True)
    rows, G = C["read"]()
    # Full products and all signed coefficients before taking absolute values.
    out.update(C["gram"](rows, G, True))
    for i, j in [(0, 1), (0, 3), (1, 2)]:
        out[i, j, (), ()] -= (4 if j == 1 else 1)*C['K']
    gains = tuple(out.pop(u) for u in diag)
    costs = Counter()
    for (x, y, a, b), v in out.items():
        if v:
            costs[x, y] += abs(v)
    assert gains == C["INCREMENTS"]
    assert costs == {(0, 0): 187128755408258306792,
                     (0, 3): 33507871889749885061190,
                     (1, 1): 304728291641579672148,
                     (1, 2): 334861238519713184508,
                     (0, 1): 287097533620503975724080}
    print("Finite corrected sums", sorted(costs.items()), flush=True)
    x = first[0]+gains[0]-P["FEES"][0]+costs[0, 0]+costs[0, 3]*F(1, 4)
    y = first[1]+gains[1]-P["FEES"][1]+costs[1, 1]+costs[1, 2]*F(1, 2)
    x += costs[0, 1]*F(17, 60)
    y += costs[0, 1]*F(15, 68)
    assert x < y
    lower = C["projection"](doc)
    rhs = (4379*x+5621*y)/20000 + C["K"]*F(3249, 5000) - F(23013, 2500)*lower
    final = rhs/(4*(10**30-4*lower))
    print("Finite corrected upper", final, flush=True)
    assert final == F(1563704979219157729331915716916059899,
                      2719999833536000000000000000000000000)
    assert F(919825, 1600000) < final < F(574891572, 10**9)
    return final


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    p = ArgumentParser(description=__doc__)
    p.add_argument('--python-rotations', action='store_true')
    args = p.parse_args()
    print("Alternative comparison conditional on the ledger and signed diagonal.", flush=True)
    data = L['read_source']()
    tags = list(map(V['unpack'], data["labels"]))
    compare(reduce_finite(tags, L['supplied'](), args.python_rotations), data)
