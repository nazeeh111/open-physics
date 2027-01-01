"""Reproduce the physical tests and check resistance to changed inputs or records."""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[1]
solve = runpy.run_path(str(ROOT/'checks'/'solve.py'))
audit = runpy.run_path(str(ROOT/'audit'/'verify.py'))
search = runpy.run_path(str(ROOT/'checks'/'gap.py'))
spectrum = runpy.run_path(str(ROOT/'audit'/'gap.py'))
demos = runpy.run_path(str(ROOT/'checks'/'examples.py'))
example = demos['example']
check = audit['check']


def packed(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':')).encode()


def expect_error(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise ArithmeticError('accepted a changed claim')


def controls():
    # The regular code check for a single-site omission. Bit 0 is on the right.
    graph = (96, 80, 40, 20, 10, 5, 3)
    numbers = (0, 55, 79)
    omitted = [[demos['sign'](i, j, graph) for j in numbers] for i in range(128)]
    raw = example('circle')['rows']
    # A new basis for the same spin closure, with a changed relative phase.
    X = solve['read'](packed({'rows': raw}))
    T = [solve['theta'](x) for x in X]
    # Adding only some of the spin partners excludes the entire circle from the input span.
    oblique = [[(x, 0) for x in row] for row in raw]
    for i in range(128):
        oblique[i][0] = solve['add'](oblique[i][0], T[0][i])
    examples = {
        'circle': (example('circle'), ('sphere', 'circle', 'none'), 'one'),
        'whole': ({'rows': list(zip(*(X+T)))}, ('sphere', 'circle', 'none'), 'circle'),
        'oblique': ({'rows': oblique}, ('sphere', 'circle', 'none'), 'none'),
        'short': (example('short'), ('sphere', 'two', 'none'), 'one'),
        'other': ({'rows': omitted}, ('pair_equations', 'none', 'none'), None),
        'mixed': (example('mixed'), ('sphere', 'two', 'none'), 'one'),
        'eleven': (example('eleven'), ('sphere', 'two', 'none'), 'one'),
        'bridge': (example('bridge'), ('sphere', 'two', 'none'), 'one'),
        'falling': (example('falling'), ('pencil', 'none', 'none'), None),
        'empty': (example('empty'), ('pencil', 'none', 'none'), None),
        'residual': (example('residual'), ('pencil', 'none', 'none'), None),
        'larger': (example('larger'), ('open', 'unknown', 'unknown'), None),
        'dense': (example('dense'), ('rank', 'none', 'none'), None),
        'tail': (example('tail'), ('rank', 'none', 'none'), None),
        'small': ({'columns': [{'0011011': ['1/2', '-1/3']}, {'1100100': 1}]},
                  ('too_small', 'none', 'none'), None),
        'wide': ({'columns': [{format(i, '07b'): 1} for i in range(11)]},
                 ('large', 'unknown', 'unknown'), None),
    }
    return examples


def negative(name, data, obj):
    verify = audit['verify']
    record = packed(obj)
    expect_error(verify, data+b' ', record)
    expect_error(verify, data, b'{"format":"spaces-1",'+record[1:])
    bad = [{'format': 'spaces-0'}, {'input_sha256': '0'*64}, {'spin_dimension': True},
           {'reason': 'optimistic'}, {'full': 'circle'}, {'extra': None}]
    if name == 'circle':
        f = json.loads(record)['frame']
        f[0][next(iter(f[0]))] = [1, 17]
        bad.extend([{'frame': f}, {'original': {'pairs': 'two', 'full': 'none'}},
                    {'pair_means': {}}, {'pivots': ['IIIIIII']*3}, {'pair_axes': [[1, 0, 0]]},
                    {'pair_axes': [[0, 0, 1], [0, 1, 0]]}, {'full_axes': [[0, 0, 1]]},
                    {'failed_somewhere': []}])
    if name == 'tail':
        bad.append({'rank_lower': 9})
    for changes in bad:
        expect_error(verify, data, packed({**obj, **changes}))
    return 2+len(bad)


def test(name, item):
    v, result, orig = item
    data = packed(v)
    cert = solve['certificate'](data)
    check(tuple(cert[k] for k in ('reason', 'pairs', 'full')) == result, (name, cert['reason']))
    if orig:
        check(cert['original']['pairs'] == orig and cert['original']['full'] == 'none',
              (name, cert['original']))
    if name in ('mixed', 'bridge', 'eleven', 'larger'):
        expected = {'mixed': (10, 'contraction'), 'bridge': (12, 'pencil'),
                    'eleven': (11, 'pencil'), 'larger': (13, None)}
        check((cert['nullity'], cert.get('reduction')) == expected[name] and
              cert['support'] == 8, name)
    if name == 'bridge':
        check(cert['chains'] == [[[12, 8, 7, 6], 6, 6]], name)
    if name in ('falling', 'empty'):
        seq = [12, 8, 7, 6, 5, 4, 3, 2, 1, 0] if name == 'falling' else [11, 6, 4, 2, 0]
        check(cert['chains'] == [[seq, 0, 0]], (name, cert['chains']))
    if name == 'residual':
        # A one-dimensional terminal space has nonzero support even though it rules out a code.
        check(cert['chains'] == [[[12, 8, 7, 6, 5, 4, 3, 2, 1], 4, 4]], 'support after rejection')
    if name == 'larger':
        check(cert['chains'] == [[[13, 10], 8, 8]]*3, 'inconclusive pencils')
    if name == 'short':
        check(cert['failed_somewhere'] == ['XIIIIII'], 'site convention')
    if name in ('circle', 'mixed', 'bridge', 'eleven'):
        check(cert['failed_somewhere'] == ['ZIIIIII'], 'missing Z test')
    record = packed(cert)
    check(audit['verify'](data, record) == cert, 'audit')
    count = negative(name, data, cert) if name in ('circle', 'small', 'tail') else 0
    if name == 'residual':
        changed = {**cert, 'chains': [[cert['chains'][0][0], 0, 0]]}
        expect_error(audit['verify'], data, packed(changed))
        count += 1
    print(name, *result, 'forgeries rejected', count, sha256(record).hexdigest(), flush=True)
    return count


def spectral(name):
    source = example(name)
    if name == 'dense':
        source = {'rows': [v[:3] for v in source['rows']]}
    data = packed(source)
    result = search['certificate'](data)
    verify = spectrum['verify']
    check(verify(data, packed(result)) == result, 'audit')
    rank = result['rank']
    d = Q(result['defect_lower'])
    miss = Q(result['miss_probability_lower'])
    if name == 'tail':
        check(rank == 8 and result['lower_eigenvalues'] == ['8', '8'] and
              d > Q(199, 250) and miss > Q(193, 100000), 'example bound')
    if name == 'dense':
        check(rank == 14 and d > 2, 'complex bound')
    if name == 'short':
        check(rank == 5 and d == miss == 0, 'zero tail')
    bad = [dict(rank=True), dict(input_sha256='a'*64), dict(tail_squared_lower='9'),
           dict(defect_lower='24'), dict(miss_probability_lower='1/2')]
    if name == 'tail':
        bad.append(dict(tail_squared_lower='18', lower_eigenvalues=['9', '9']))
    for change in bad:
        expect_error(verify, data, packed({**result, **change}))
    print(name, 'rank', rank, 'defect', d, 'miss probability', miss,
          'forgeries rejected', len(bad), flush=True)
    return len(bad)


def malformed():
    bad = [b'{}', b'{"rows":[[1]]}', b'{"columns":[{}]}', b'{"rows":3,"rows":2}',
           b'{"columns":[{"0000000":true}]}', b'{"columns":[{"1000000":1e0}]}',
           b'{"columns":[{"0000002":1}]}', b'{"columns":[{"0000000":"1/0"}]}',
           b'{"columns":[{"0000000":[1,2,3]}]}', b'{"columns":[{"0000000":1,"0000000":2}]}']
    for data in bad:
        expect_error(solve['read'], data)
        expect_error(audit['inputs'], data)
    print('rejected by both parsers', len(bad), flush=True)


def main():
    cases = controls()
    gaps = ['gap-'+s for s in ('tail', 'dense', 'short')]
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('case', nargs='?', choices=[*cases, *gaps, 'inputs'])
    arg = p.parse_args().case
    # Reuse exact physical matrices for repeated mutations of the same record only.
    obs = audit['observables']
    cached = lru_cache(maxsize=4)(obs)
    audit['verify'].__globals__['observables'] = lambda X, singles=False: cached(
        tuple(tuple(c) for c in X), singles)
    spectrum['verify'].__globals__['matrices'] = lru_cache(maxsize=1)(spectrum['matrices'])
    count = 0
    if arg in ('inputs', None):
        malformed()
    for name in ([arg] if arg else [*cases, *gaps]):
        if name in gaps:
            count += spectral(name[4:])
        elif name in cases:
            count += test(name, cases[name])
    print('all selected controls passed, changed records or inputs rejected', count)


if __name__ == '__main__':
    main()
