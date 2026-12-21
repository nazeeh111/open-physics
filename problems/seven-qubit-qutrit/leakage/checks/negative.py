"""Fail-closed controls on the actual inputs. Does not modify the files."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run
from run import paired, single, small
from stabilizers import canonical, symmetry

rejected = []


def reject(reason, fn, *args):
    with redirect_stdout(StringIO()):
        try:
            fn(*args)
        except ValueError as exc:
            if str(exc) != reason:
                raise
            rejected.append(reason)
            return
    raise RuntimeError('accepted invalid input at ' + reason)


def main():
    global_case, four, two = map(run.read, ('small', 'parity4', 'pair0'))
    empty = dict(tests=[], neg=[])
    reject('certificate name', run.read, 'pair3')
    for label in ('4000000', '0000333', '0000004'):
        reject('invalid compressed error', single.profile, 4, label)
    for label in ('00000', '0000005', 'q000000'):
        reject('bad word', single.profile, 4, label)
    for lab, v, c, reason in (
            (['sq', '0000004'], [1], 1, 'square'),
            (['q', 0, 0, 0, 0, 0], [1], 1, 'probe type'),
            (['a', 0, 0, 0, 0, 0], [1, 2], 1, 'probe length'),
            (['a', 0, 0, 0, 0, 0], [True], 1, 'integer probe'),
            (['a', 0, 0, 0, 0, 0], [1], 0, 'probe multiplier')):
        reject(reason, single.lower, 4, dict(four, tests=[[lab, v, c]]))
    for cap in ([0, 10, 9], [1, 10, 8], [1, 10.0, 9]):
        reject('A2 multiplier', small.lower, dict(global_case, **empty, cap=cap))
    reject('no positive lower bound', small.lower, dict(global_case, **empty))
    reject('defect multiplier', small.lower, dict(global_case, tests=[], neg=[['0000000', -1]]))
    reject('no positive lower bound', single.lower, 4, empty)
    for test in (['zero', 24, 1], ['F', 1, -1], ['invalid', 1, 1]):
        reject('upper probe', single.upper, 4, dict(four, upper=[test]))
    masks, low = canonical(0)
    ctx = masks, *symmetry(two, masks, low)
    for key, value, reason in (
            ('gen', [[0]*10], 'permutation of test set'),
            ('gen', [[1024]*10], 'binary map'),
            ('tau', [1]*9+[0], 'spin signs')):
        reject(reason, symmetry, dict(two, **{key: value}), masks, low)
    for x, w in ((low.index(False), 1), (0, -1)):
        reject('defect must have a low-weight representative', paired.model, 0,
               dict(two, neg=[[x, w]]))
    reject('integer probes', paired.lower, ctx,
           dict(two, tests=[['A', [0]*1024, [[1.0]]]]))
    for test, reason in ((['anti', 1, 1, 1], 'anticommuting pair'),
                         (['anti', 0, 2], 'upper multiplier'),
                         (['sq', 0, -1], 'upper multiplier'),
                         (['F', 1024, 1], 'upper multiplier'),
                         (['dummy', 0, 1], 'upper probe')):
        reject(reason, paired.upper, ctx, dict(two, upper=[test]))
    reject('lower denominator or tail', run.conclude, 'small', global_case, (-1, -1, 2))
    reject('A2 coefficient', run.conclude, 'small', global_case, (-1, 0, 128))
    den = 128*sum(w for _, w in global_case['neg'])
    reject('global lower value', run.conclude, 'small', global_case, (0, 0, den))
    for name, (d, u) in run.LIMITS.items():
        data = run.read(name)
        reject('table entry', run.conclude, name, data, (-d, 0, 10**6), (u-1, 0, 1000))
        reject('table entry', run.conclude, name, data, (-d-1, 0, 10**6), (u, 0, 1000))
        reject('tradeoff comparison', run.conclude, name, data, (-1, 0, 1), (1, 0, 2))
    print('Rejected', len(rejected), 'altered inputs and boundary cases at',
          len(set(rejected)), 'distinct checks.')


if __name__ == '__main__':
    main()
