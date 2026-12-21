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
SOURCE = '2ea1064b685eb6e89856f42e2a2cdea6c3de9eb9c846f95ee0f7fb46579cd3d4'
LEDGER = '8c7f77c45ac833b1625d448d682640ba2d20ded112a45e1aecfaa52a82be6e7e'
COST = 38587276798409686860636160000
DIAG = (4599122055021203846100373183520, 4599122744323935678540396429168)
RESIDUAL = 284712582696656390920932
COUNT = 640017
NONZERO = 503802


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


def reduce_ledger(tags, raw):
    out = Counter(dict(zip(tags, validate(raw), strict=True)))
    pivots = WORDS['eliminate'](out, tags)
    diag = tuple(out.pop((i, i, (), ())) for i in (0, 1))
    rest = sum(map(abs, out.values()))
    CHECK(pivots == 278392 and diag == DIAG and rest == RESIDUAL,
          'rotation pivots, diagonal or residual')
    print('Pivots', pivots, 'diagonals', *diag, 'residual', rest, flush=True)
    basic = CORE['mass_upper'](*diag, rest, D)
    CHECK(4*basic < B, 'variational threshold')
    print('Before projection', basic, flush=True)
    return basic


if __name__ == '__main__':
    reduce_ledger(labels(read_source()), supplied())
