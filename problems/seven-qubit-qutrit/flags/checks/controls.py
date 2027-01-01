"""Verify fixed physical examples, bad reduction, resumable cuts and forged records."""
from copy import deepcopy
from itertools import product
import json
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
DEMO = run_path(str(HERE / 'examples.py'))
TEST = run_path(str(HERE / 'prune.py'))
AUDIT = run_path(str(HERE.parent / 'audit' / 'verify.py'))
OLD = AUDIT['OLD']


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def pack(x):
    return json.dumps(x, sort_keys=True, separators=(',', ':')).encode()


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise ArithmeticError('invalid input or record accepted')


def scalar_action(ops):
    # If a tensor product acts by one scalar on all columns, its rotation
    # fixes these three-component vectors, by induction on previously fixed sites.
    known = []
    for i in (2, 4, 6, 0, 1, 3, 5):
        def triplet(extra):
            for letter in 'XYZ':
                word = ['I']*7
                word[i] = letter
                if extra:
                    word[extra[0]] = extra[1]
                yield ops[''.join(word)]

        vectors = []
        for x in [None]+[(j, p) for j in known for p in 'XYZ']:
            triple = list(triplet(x))
            vectors += [[A[a][b] for A in triple] for a, b in product(range(8), repeat=2)]
        check(OLD['rank'](vectors) >= 2, ('fixed axes', i))
        known.append(i)
    print('free · seven local scalar factors forced')


# Each tuple contains the result, the upper bound on k, then the first trial's dimensions.
CASES = {
    'free': ('pair_exclusion', 'none', 'none', 14, 11, 14, 5),
    'larger': ('recovered', 'two', 'none', 13, 10, 13, 6),
    'diagonal': ('full_exclusion', 'unknown', 'none', 14, 11, 15, 14, 5),
    'open': ('unresolved', 'unknown', 'unknown', 15, 12, 19, 8, 8),
    'sixteen': ('pair_exclusion', 'none', 'none', 16, 13, 24, 5),
    'quadratic': ('pair_exclusion', 'none', 'none', 13, 10, 0),
    'circle': ('six_or_less', 'circle', 'none'),
    'mixed': ('small_kernel', 'two', 'none', 10),
    'dense': ('rank', 'none', 'none', 0),
    'limit': ('limit', 'unknown', 'unknown'),
    'unlucky': ('limit', 'unknown', 'unknown', 27),
}


def run(name):
    data = pack(DEMO['example'](name))
    record = TEST['solve'](data)
    verdict = AUDIT['verify'](data, pack(record))
    check(pack(record) == pack(verdict), name)
    step = verdict.get('steps', [{}])[0]
    summary = tuple(verdict[k] for k in ('reason', 'pairs', 'full', 'kernel_upper') if k in verdict)
    summary += tuple(step[k] for k in ('after_cuts', 'quadratic', 'cubic', 'with_singles') if k in step)
    print(name, *summary, flush=True)
    check(summary == CASES[name], (name, summary))
    reject(AUDIT['verify'], data + b' ', pack(record))
    if name in ('free', 'larger', 'diagonal', 'open', 'sixteen', 'quadratic'):
        X = OLD['close'](OLD['inputs'](data), OLD['spin'])
        ops = OLD['observables'](X, name == 'free')
        k = 28-OLD['rank'](OLD['exterior'](ops))
        check(len(X) == 8 and k == summary[3], ('exact dimension', name, k))
        if name == 'free':
            scalar_action(ops)
    if name == 'diagonal':
        check(step['triples'] == 22 and step['axes'] == [2, 5, 8, 11, 14, 17, 6], 'triple list')
        changed = deepcopy(record)
        changed['steps'][0]['triples'] = 0
        reject(AUDIT['verify'], data, pack(changed))
        no = TEST['solve'](data, singles=False)
        check(AUDIT['verify'](data, pack(no))['full'] == 'unknown', 'without triples')
    if name == 'open':
        forged = dict(record, pairs='none', full='none')
        reject(AUDIT['verify'], data, pack(forged))
        follow = TEST['solve'](data, start=1, count=1, singles=False)
        check(AUDIT['verify'](data, pack(follow))['steps'][0]['index'] == 1, 'resume')
    if name == 'larger':
        check(step['support'] == [5, 6] and verdict['original']['pairs'] == 'one', 'recovery')
        failed = step['witness']['test']['failed_somewhere']
        check('ZIIIIII' in failed, 'first-site Z')
        print('Recovered chart. Failed single-site tests', failed)
        bad = deepcopy(record)
        bad['steps'][0]['witness']['columns'][0] = [[0, 0]]*8
        reject(AUDIT['verify'], data, pack(bad))
    if name == 'free':
        bad = deepcopy(record)
        bad['steps'][0]['cubic'] -= 1
        reject(AUDIT['verify'], data, pack(bad))
    if name == 'unlucky':
        check(record['spin_dimension'] == 8, 'lost coordinates')
    if name == 'limit':
        check(record['spin_dimension'] == 'at_least_22', 'large space')
    if name == 'quadratic':
        reject(AUDIT['verify'], data, b'{"steps":[],' + pack(record)[1:])
        reject(TEST['solve'], data, 255, 2)


def main():
    check(set(CASES) == set(DEMO['EXAMPLES']), 'uncovered example')
    for example in CASES:
        run(example)
    for raw in (b'{"columns":[{}]}', b'{"rows":[[1]]}', b'{"columns":[{"0000000":true}]}',
                b'{"columns":[{"0000000":1,"0000000":2}]}'):
        reject(TEST['solve'], raw)
        reject(OLD['inputs'], raw)
    print('All physical examples and rejection controls passed.')


if __name__ == '__main__':
    main()
