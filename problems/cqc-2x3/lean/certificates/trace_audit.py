"""Read the trace catalogue via direct three by three Weyl matrix products.

Run on the output directory of fixed_catalog.py. Only the Python standard
library is used. No generator or Lean module is imported. The expected
inputs are the canonical generated texts verified by fixed_catalog.py.
"""
import argparse
import hashlib
import re
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from pathlib import Path


def require(test, error):
    if not test:
        raise ValueError(error)


# A monomial is a sorted tuple of variable indices. In each column j the
# mode w^(ab) D^a S^b has one nonzero entry, in row j+b with phase a(j+2b).
# Addition of phase exponents is modulo three.
MODES = {
    'T': [(a, b, a + 3*b) for a in range(3) for b in range(3)],
    'U': [(a, 0, 9+a) for a in range(3)],
    'V': [(0, b, 12+b) for b in range(3)]
}


def trace(word):
    """Twice the normalized real trace on Hermitian inputs, as a polynomial.

    On these inputs the coefficient of mode (-a,-b) is the conjugate
    of the coefficient of (a,b). Negating all mode indices and the
    starting column preserves the phase of a closed path. Thus the
    conjugate trace has the same monomials with conjugated phases.
    """
    total = Counter()
    for origin in range(3):
        paths = {(origin, 0, ()): 1}
        for letter in reversed(word):
            out = Counter()
            for (j, phase, monomial), times in paths.items():
                for a, b, key in MODES[letter]:
                    row = (j+b) % 3
                    e = (phase + a*(j+2*b)) % 3
                    out[row, e, monomial+(key,)] += times
            paths = out
        for (row, phase, monomial), times in paths.items():
            if row == origin:
                total[tuple(sorted(monomial))] += (2 if phase == 0 else -1)*times
    require(all(x % 3 == 0 for x in total.values()), word)
    return {m: x//3 for m, x in total.items() if x}


def normalized_pair(letter):
    data = trace(letter*2)
    require(all(x % 2 == 0 for x in data.values()), 'pair')
    return {m: x//2 for m, x in data.items()}


def permutations():
    indices = [mode for letter in 'TUV' for mode in MODES[letter]]
    for u in (1, -1):
        for v in (1, -1):
            p = [None]*len(indices)
            for a, b, k in indices:
                i, j = (a*u) % 3, (b*v) % 3
                p[k] = i+3*j if k < 9 else 9+i if k < 12 else 12+j
            require(sorted(p) == list(range(15)), 'orientation')
            yield tuple(16**j for j in p)


POWERS = list(permutations())


@lru_cache(maxsize=100000)
def representative(factors):
    require(len(factors) < 16, 'exponent carry')
    return min(sum(p[i] for i in factors) for p in POWERS)


def column(word, extra):
    # The route cancels the trace, so the stored vector is its negative.
    factors = normalized_pair('T')
    if extra == 'U':
        factors = {a+b: x*y for a, x in factors.items()
                   for b, y in normalized_pair('U').items()}
    result = Counter()
    for a, x in trace('T'+word).items():
        for b, y in factors.items():
            result[representative(tuple(sorted(a+b)))] -= x*y
    return sorted((k, v) for k, v in result.items() if v)


def jordan(a, b):
    result = defaultdict(Fraction)
    for x, c in a.items():
        for y, d in b.items():
            result[x+y] += Fraction(c*d, 2)
            result[y+x] += Fraction(c*d, 2)
    return result


def slots(data):
    """Expand the two symmetric feature forms, one matrix entry at a time."""
    u, v = {'U': 1}, {'V': 1}
    t = jordan(u, v)
    components = [u, v, jordan(u, u), jordan(v, v), t, jordan(u, t), jordan(v, t)]
    expected = defaultdict(Counter)
    for name in ['n', 'd']:
        raw = data.split('def '+name+'View ', 1)[1].split(':= ![\n', 1)[1].split(']]', 1)[0]
        matrix = [line.strip().removeprefix('![').removesuffix('],').split(', ')
                  for line in raw.splitlines()]
        require(len(matrix) == 7 and all(len(r) == 7 for r in matrix), 'view dimensions')
        for i, row in enumerate(matrix):
            for j, s in enumerate(row):
                require(matrix[j][i] == s, 'symmetry')
                if s == '0':
                    continue
                require(s == f'{name} {min(i,j)} {max(i,j)}', s)
                cell = expected[s.replace(' ', '')]
                for x, a in components[i].items():
                    for y, b in components[j].items():
                        # A row uses twice a normalized trace. The common
                        # scalar in Scheme.total is 192.
                        for l, r in [(x, y), (y, x)]:
                            if name == 'n':
                                cell['T'+l+r, 'T'] += 48*a*b
                            else:
                                cell['T'+l+r, 'T'] -= 16*a*b
                                cell[l+'T'+r, 'T'] -= 32*a*b
    expected['s00'] = Counter({('TVV', 'U'): 96, ('VTV', 'U'): -96})
    return expected


def unpack(row):
    n, coeff, keys = row
    out = []
    base = 2**224
    for _ in range(n):
        c = ((coeff + base//2) & (base - 1)) - base//2
        k = keys & (base - 1)
        require(k < 2**63 and 0 < abs(c) < 2**23, 'packed digit')
        out.append((k, c))
        coeff = (coeff - c) >> 224
        keys >>= 224
    require((coeff, keys) == (0, 0), 'trailing digits')
    return out


def controls():
    require(trace('') == {(): 2} and trace('UV') == {(9, 12): 2}, 'normalization')
    require(trace('TT')[(1, 2)] == 4, 'pair convention')
    key = (10, 11, 13, 14)
    require(trace('UUVV')[key] == 8 and trace('UVUV')[key] == -4, 'phase')
    require(unpack((2, 2**224 - 3, 7)) == [(7, -3), (0, 1)], 'signed digits')
    for row in [(1, 2**224 - 3, 7), (1, 1, 2**224), (1, 0, 0)]:
        try:
            unpack(row)
        except ValueError:
            continue
        raise ValueError('accepted a damaged digit')


def audit(root):
    controls()
    manifest = Path(__file__).with_name('fixed-source.sha256')
    rows = [line.split() for line in manifest.read_text().splitlines()]
    hashes = {p: h for h, p in rows}
    require(len(hashes) == len(rows) == 209, 'manifest')

    def read(n):
        f = root/'CQC'/(n+'.lean')
        data = f.read_bytes()
        require(hashlib.sha256(data).hexdigest() == hashes[f.name], f)
        return data.decode()

    patterns = {}
    for i in range(10):
        pieces = read('RectLibrary'+str(i)).split('\nnamespace P')
        for item in pieces[1:]:
            name = 'P'+item.splitlines()[0]
            src = item.split('def data : Nodes := [', 1)[1].split(']', 1)[0]
            nodes = [(int(a), int(b)) for a, b in re.findall(r'\((\d+),(-?\d+)\)', src)]
            match = re.search(r'def term : Pattern := ⟨\[([TUV,]+)\], ([TU]), data⟩', item)
            require(match and name not in patterns, name)
            word, extra = match.groups()
            word = word.replace(',', '')
            require(name == 'P'+word+('aux' if extra == 'U' else ''), name)
            require(nodes == column(word, extra), ('Weyl coefficients', name))
            patterns[name] = (word, extra, nodes)
        print('Library', i, 'cumulative patterns', len(patterns), flush=True)
    require(len(patterns) == 90, 'library size')
    expected = slots(read('RectSlotView'))
    parsed = {}
    for i in range(5):
        source = read('RectSlotPart'+str(i))
        for key, value in re.findall(r'def ([nds]\d\d) \(m : ℤ\) : InstanceList := \[([^]]*)\]', source):
            require(key not in parsed, key)
            terms = [(x, int(y)) for x, y in re.findall(r'\((P\w+)\.term,m\*\((-?\d+)\)\)', value)]
            coeff = Counter()
            for name, k in terms:
                coeff[patterns[name][:2]] += k
            require(dict(coeff) == dict(expected[key]), ('feature matrix', key))
            parsed[key] = terms
    require(len(parsed) == 30 and set(parsed) == set(expected), 'slot count')
    combined = read('RectSlotSum')
    require('inputs := p.inputs ++ q.inputs' in combined, 'append rule')
    require('combineContributions (combineContributions (nBlock n) (dBlock d)) (sBlock s)'
            in combined and '(calculation n d s).inputs' in combined, 'selection rule')
    terms, used = [], set()
    for prefix, count in [('n', 10), ('d', 19), ('s', 1)]:
        header = 'private def '+prefix+'Block '
        body = combined.split(header, 1)[1].split(' :=\n', 1)[1].split('\n\n', 1)[0]
        lines = body.splitlines()
        require(len(lines) == 2*count+1, prefix)
        order = 'v0'
        for i in range(count):
            line = lines[2*i]
            pat = r'  let v(\d+) := singleContribution \(([nds]\d\d) (\([nd] \d \d\)|s)\) \3'
            m = re.fullmatch(pat, line)
            require(m and int(m[1]) == i and m[2][0] == prefix, line)
            key, arg = m[2], m[3]
            require(key not in used and arg == ('s' if key == 's00' else '('+' '.join(key)+')'), line)
            require(lines[2*i+1].endswith(f'(good_{key} {arg}) (eval_{key} {arg})'), key)
            used.add(key)
            terms.extend((arg, name, k) for name, k in parsed[key])
            if i:
                order = f'(combineContributions {order} v{i})'
        require(lines[-1].strip() == order, 'addition order')
    require(used == set(parsed) and {n for _, n, _ in terms} == set(patterns), 'selection')
    text = read('RectMultipliers').split(': List ℤ := [\n', 1)[1].split(']', 1)[0]
    require([s.strip() for s in text.split(',')] == [f'{x}*({k})' for x, _, k in terms], 'multipliers')
    data = re.findall(r'⟨(\d+), (-?0x[\da-f]+), (0x[\da-f]+)⟩', read('RectBank'))
    require(len(data) == len(terms) == 130, 'packed size')
    total = 0
    for (_, name, _), row in zip(terms, data, strict=True):
        nodes = unpack(tuple(int(x, 0) for x in row))
        require(nodes == patterns[name][2], ('packed row', name))
        total += len(nodes)
    require(total == 23496, 'coefficient count')
    print('Checked 90 Weyl polynomials, 30 feature entries, 130 packed rows and 23496 coefficients.')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('directory', type=Path)
    audit(p.parse_args().directory)
