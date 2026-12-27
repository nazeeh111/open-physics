"""Recompute the 77 polynomial cancellations from the generated Lean inputs.

Uses ordinary integer addition by exponent vector. No routing network,
generator or numerical search is imported. Run after fixed_catalog.py,
rectaudit.py and trace_audit.py on the same directory.
"""
import argparse
import hashlib
import json
import re
import sys
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import rectaudit as matrices
import trace_audit as traces

require = matrices.require
# The coordinates are ordered as T, U, V. Only T has two frequency indices.
FREQ = [(i % 3, i // 3) for i in range(9)] + [(i, 0) for i in range(3)] + [
    (0, j) for j in range(3)
]
BAR = [(-i) % 3 + 3*((-j) % 3) for i, j in FREQ[:9]] + [9, 11, 10, 12, 14, 13]
SYMBOL = [f'.p ({i},{j})' for i, j in FREQ[:9]] + [
    f'.{k} {v}' for k in 'fg' for v in range(3)
]


@lru_cache(None)
def tokens(word):
    require(word.startswith('[') and word.endswith(']'), 'word')
    return tuple(SYMBOL.index(s) for s in word[1:-1].split(', '))


def charge(word):
    return tuple(sum(FREQ[k][j] for k in word) % 3 for j in (0, 1))


@lru_cache(None)
def band(axis, target):
    """Terms from 1, y and y^2 with total character equal to target."""
    indices = range(9+3*axis, 12+3*axis)
    return [(degree, word) for degree in range(3)
            for word in product(indices, repeat=degree) if charge(word) == target]


def key(word):
    return traces.representative(tuple(sorted(word)))


@lru_cache(None)
def locations(words, axis):
    # The first word is conjugated. Average directly over both translations
    # by retaining just the monomials with total frequency zero.
    out = []
    for left in words:
        row = tuple(BAR[i] for i in left)
        for right in words:
            term = row+right
            d = tuple(-v % 3 for v in charge(term))
            if axis is None:
                require(d == (0, 0), 'ordinary sector')
                out.append(((0, key(term)),))
            else:
                choices = band(axis, d)
                require(choices, 'wrong transverse sector')
                out.append(tuple((i, key(term+t)) for i, t in choices))
    return out


def polynomial(words, axis, scales, matrix):
    totals = Counter()
    entries = (v for line in matrix for v in line)
    for v, terms in zip(entries, locations(words, axis), strict=True):
        if v:
            for i, index in terms:
                totals[index] += scales[i]*v
    return totals


def centering(body, letter):
    # E(TTU) or E(TTV), with the factor two from the trace convention.
    factor = traces.trace('TT'+letter)
    raw = body.split('def front : MultisetTerms := [\n', 1)[1].split(')]\n', 1)[0]+')'
    terms = Counter()
    for line in raw.split(',\n'):
        match = re.fullmatch(r'  \((\[[^]]+\]), (-?\d+)\)', line)
        require(match, line)
        word = tokens(match[1])
        require(charge(word) == (0, 0), 'centering sector')
        value = int(match[2])
        for t, w in factor.items():
            terms[key(word+t)] += w*value
    return terms


def form(body, gram, kind, i):
    raw = body.split('def names : Words := [\n', 1)[1].split(']]\n', 1)[0]+']'
    names = tuple(tokens(s.strip()) for s in raw.split(',\n'))
    n = len(names)
    require(f'def raw := entry {n} fullRows' in body, 'width')
    if i < 4:
        axis = None
        factor = (16, 32, 32, 64)[i]
        require(f'Large.ordinary names raw {factor})' in body, 'sector multiplier')
        weights = [factor]
    else:
        axis = 0 if kind == 'B' and i < 7 else 1
        side = ('left', 'right')[axis]
        require(f'Direction.{side}.localForm wt names raw' in body, 'localizing axis')
        match = re.search(r'def wt : Weights := ⟨(-?\d+),(-?\d+),(-?\d+)⟩', body)
        require(match and n == 90, 'band data')
        weights = list(map(int, match.groups()))
    # The lifted proof matrix uses 80 extra bits of scale. The polynomial
    # uses its exact integral quotient, including for negative entries.
    matrix = matrices.unpack(gram, 'fullRows', n, 224)
    for row in matrix:
        for j, x in enumerate(row):
            row[j], r = divmod(x, 2**80)
            require(r == 0, 'nonintegral matrix entry')
    return polynomial(names, axis, weights, matrix)


def summary(body):
    head = re.search(r'def summary : Batch := ⟨(\d+), collect 28672 \[([^]]*)\]⟩', body)
    require(head, 'batch syntax')
    count = int(head[1])
    digits = [int(s, 16) for s in head[2].split(',')]
    require(len(digits) == (count+127)//128, 'block count')
    terms = {}
    for block in digits:
        for _ in range(min(128, count-len(terms))):
            block, word = divmod(block, 2**224)
            v, k = divmod(word, 2**64)
            require(k < 2**60 and k not in terms, 'bad or repeated key')
            terms[k] = v-2**159
        require(block == 0, 'trailing bits')
    return terms

def prices(directory):
    sums = (directory/'RectMultipliers.lean').read_text().split(
        ': List ℤ := [\n', 1)[1].split(']', 1)[0]
    factors = []
    for term in sums.split(','):
        m = re.fullmatch(r'(?:\(([nd]) (\d) (\d)\)|(s))\*\((-?\d+)\)', term.strip())
        require(m, 'bad multiplier')
        factors.append((m[1], int(m[2] or 0), int(m[3] or 0), int(m[5])))
    bank = (directory/'RectBank.lean').read_text()
    packed = re.findall(r'⟨(\d+), (-?0x[\da-f]+), (0x[\da-f]+)⟩', bank)
    dense = [traces.unpack(tuple(int(q, 0) for q in row)) for row in packed]
    require(len(factors) == len(dense) == 130 and sum(map(len, dense)) == 23496, 'trace bank')
    return list(zip(factors, dense, strict=True))


def trace_sum(factors, statement):
    tab = {c: json.loads(matrices.literal(statement, c+'p', 'Entries').replace('!', ''))
           for c in 'nd'}
    skew = int(matrices.literal(statement, 'kp', 'ℤ'))
    out = Counter()
    for (c, i, j, v), column in factors:
        m = v*(tab[c][i][j] if c else skew)
        require(abs(m) < 2**135, 'coefficient size')
        for key_, x in column:
            out[key_] += m*x
    return out


def balanced(left, right, why):
    diff = left.copy()
    diff.update(right)
    bad = next(((k, v) for k, v in diff.items() if v), None)
    require(bad is None, (why, bad))


def check(directory, label, statement, bank):
    screen = (directory/f'RectScreen{label}.lean').read_text()
    gram = (directory/f'RectGram{label}.lean').read_text()
    count = 10 if label.startswith('B') else 7
    names = [f'Form{i}' for i in range(count)]+['ZeroU', 'ZeroV']
    construction = re.search(r'def screen := ([^\n]+)', screen)
    require(construction and re.findall(r'(\w+)\.summary', construction[1]) == names,
            'component order')
    total = Counter()
    nrows = 0
    for i, name in enumerate(names):
        part = screen.split('\nnamespace '+name+'\n', 1)[1].split('\nend '+name+'\n', 1)[0]
        recorded = summary(part)
        if i < count:
            header = f'CQC.Cover.Packed.Gram{label}Block{i}'
            blocks = gram.split('\nnamespace '+header+'\n')
            require(len(blocks) == 3, header)
            body = '\n'.join(t.split('\nend '+header+'\n')[0] for t in blocks[1:])
            recomputed = form(part, body, label[0], i)
        else:
            recomputed = centering(part, name[-1])
        balanced(recomputed, recorded, (label, name))
        nrows += len(recorded)
        total.update(recorded)
    target = trace_sum(bank, statement)
    balanced(total, target, (label, 'final sum'))
    print(label, count, 'forms, two centerings,', nrows, 'terms, zero residual', flush=True)
    return count, nrows


def controls():
    require(len(FREQ) == 15 and len(BAR) == 15 and all(BAR[BAR[i]] == i for i in BAR), 'adjoint')
    require(tokens('[.p (2,1), .g 1, .f 2]') == (5, 13, 11), 'symbol order')
    require(charge((5, 13, 11)) == (1, 2), 'charge')
    for a in range(2):
        q = 9+3*a
        test = polynomial(((),), a, (1, 2, -3), [[1]])
        expect = {0: 1, key((q,)): 2, key((q, q)): -3, key((q+1, q+2)): -6}
        require(test == expect, 'band multiplicities')
        require(len(band(a, (1-a, a))) == 4, 'nonconstant sector')
    value = 7+((2**159-2) << 64)
    def one(v):
        return summary(f'def summary : Batch := ⟨1, collect 28672 [{hex(v)}]⟩')
    require(one(value) == {7: -2}, 'negative value')
    balanced(Counter({7: 2}), one(value), 'cancellation')
    for f in [lambda: one(value+2**224),
              lambda: balanced(Counter({7: 3}), one(value), 'changed coefficient')]:
        try:
            f()
        except ValueError:
            continue
        raise ValueError('accepted damaged control')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--only', nargs='+', choices=matrices.IDS, metavar='LABEL')
    args = parser.parse_args()
    controls()
    folder = args.directory/'CQC'
    ids = args.only or matrices.IDS
    require(len(set(ids)) == len(ids), 'repeated case')
    files = (HERE/'fixed-source.sha256').read_text().splitlines()
    expected = {row.split()[1]: row.split()[0] for row in files}
    require(len(expected) == len(files) == 209, 'manifest')
    used = ['RectBank.lean', 'RectMultipliers.lean']
    used += [f'Rect{part}{k}.lean' for k in ids for part in ['Gram', 'Screen']]
    used += [f.name for f in folder.glob('RectPrice*.lean')]
    for name in used:
        require(hashlib.sha256((folder/name).read_bytes()).hexdigest() == expected[name], name)
    statements = matrices.prices(folder)
    factors = prices(folder)
    rows = [check(folder, n, statements[n], factors) for n in ids]
    blocks, terms = zip(*rows, strict=True)
    print('Verified', sum(blocks), 'matrix expansions,', 2*len(rows), 'centering expansions,',
          sum(terms), 'summary terms and', len(ids), 'complete cancellations.')


if __name__ == '__main__':
    main()
