#!/usr/bin/env python3
"""Verify the signed ledger and the infinitesimal-rotation elimination.

This module runs on Python 3.10+ with no third-party imports. Direct
execution checks the supplied ledger. Use bound.py for the full proof,
including regeneration from the integer factors.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from runpy import run_path
import gzip
import json

ROOT = Path(__file__).resolve().parent
CORE = run_path(str(ROOT.parent / 'variational.py'))
CHECK = CORE['check']
WORDS = CORE['core']
D = 10**15
B = F(23013, 10000)
SOURCE = 'e3194b5835a02e339c500e63a72598849b7311b4d46ebd5372c6938c55fa9b2c'
LEDGER = 'f2c6c42f09f26b231c9ad622b27e3830e147630fd0090ebbbcee219fd42bd14f'
COST = 38601796675418331994250240000
DIAG = (4599107868472580437987410245376, 4599146738431355060094994150192)
RESIDUAL = {
    (0, 0): 6458166650321868563761088,
    (0, 3): 2072855091025619114452756,
    (1, 1): 9547520657122019775569136,
    (1, 2): 2277800977374874032704628,
    (0, 1): 8209691770262777742265184,
}
TAIL = {
    (0, 0): 182815876542378560352,
    (0, 3): 207626962641889715560,
    (1, 1): 293227471415676756448,
    (1, 2): 322067356593681191944,
    (0, 1): 1022906473199685498364,
}
COUNT = 512564
NONZERO = 381203


def digest(data):
    return sha256(data).hexdigest()


def read_source():
    blob = (ROOT / 'factors.json.gz').read_bytes()
    CHECK(digest(blob) == SOURCE, 'source file digest')
    doc = json.loads(gzip.decompress(blob))
    CHECK(doc['scale'] == D and len(doc['labels']) == COUNT, 'dimensions')
    T = CORE['input_cost'](doc)
    CHECK(T == COST and 4*T < D**2, 'input cost')
    print('Scale', D, 'input cost', T, 'margin', D**2-4*T, flush=True)
    return doc


def labels(doc):
    tags = list(map(WORDS['checked_key'], doc['labels']))
    CHECK(len(tags) == len(set(tags)) == COUNT, 'label count or duplication')
    return tags


def validate(raw):
    CHECK(digest(raw) == LEDGER, 'signed ledger digest')
    lines = raw.splitlines()
    CHECK(len(lines) == COUNT and sum(v != b'0' for v in lines) == NONZERO,
          'ledger length or nonzero count')
    print('Signed ledger', LEDGER, len(lines), NONZERO, flush=True)
    return list(map(int, lines))


def supplied():
    return gzip.decompress((ROOT / 'ledger.txt.gz').read_bytes())


def read_large():
    rows = json.loads((ROOT / 'large.json').read_bytes())
    out = {WORDS['checked_key'](k): WORDS['integer'](v) for k, v in rows}
    CHECK(len(out) == len(rows) == 445, 'large terms')
    CHECK(all(abs(t) > 10**19 for t in out.values()), 'size of a large term')
    return out


def prices(out, pivots):
    d = tuple(out.pop((i, i, (), ())) for i in (0, 1))
    CHECK(pivots == 214521 and d == DIAG, 'pivots or diagonal')
    rest = Counter()
    small = Counter()
    large = {}
    for key, z in out.items():
        if z:
            rest[key[:2]] += abs(z)
            if abs(z) > 10**19:
                large[key] = z
            else:
                small[key[:2]] += abs(z)
    CHECK(rest == RESIDUAL and small == TAIL, 'five classes')
    CHECK(large == read_large(), 'large coefficient list')
    print('Pivots', pivots, 'diagonals', *d, flush=True)
    print('Residual', sum(rest.values()), 'tail', sum(small.values()), flush=True)
    basic = CORE['mass_upper'](*d, sum(rest.values()), D)
    CHECK(4*basic < B and 4*basic-1 < F(3249, 2500), 'variational threshold')
    print('Before correction', basic, flush=True)
    return d, large, small


def reduce_ledger(tags, raw):
    out = Counter(dict(zip(tags, validate(raw), strict=True)))
    rank = WORDS['eliminate'](out, tags)
    return prices(out, rank)


if __name__ == '__main__':
    reduce_ledger(labels(read_source()), supplied())
