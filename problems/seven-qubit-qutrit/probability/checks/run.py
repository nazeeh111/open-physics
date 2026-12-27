"""Run the integer proof once, then try damaged input data in memory."""
from contextlib import redirect_stdout
from copy import deepcopy
from io import StringIO
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import family
import fourth
import overlap


def reject(reason, f, *args):
    try:
        with redirect_stdout(StringIO()):
            f(*args)
    except ValueError:
        print('Rejected', reason, flush=True)
        return
    raise ArithmeticError('accepted ' + reason)


def main():
    frames = {}
    for mode in overlap.LIMITS:
        data = json.loads((HERE / (mode + '.json')).read_bytes())
        overlap.replay(data, mode)
        frames[mode] = data
    z = json.loads((HERE / 'fourth.json').read_bytes())
    rows = fourth.expand(z)
    fourth.verify(z, rows)
    print('Laurent family passed', family.check(family.family()), 'self-tests and rank identities')

    reject('incorrect hypotheses', overlap.replay, frames['spin'], 'all')
    reject('spin row in general problem', overlap.identity, {}, ['spin', 0, 1, 0, 0, 0], 1, 'all')
    reject('displaced spin row for pure only', overlap.identity, {}, ['spin', 0, 1, 1, 0, 0], 1, 'five')
    reject('unwarranted layer relation', overlap.identity, {}, ['comp', 7], 1, 'spin')
    reject('negative multiplier', overlap.positive, {}, ['max', 0, 0, 0, 0], [], -1)
    reject('excessive weight', overlap.identity, {}, ['kl', 0, 1, 3, 0, 0, 0, 0], 1, 'all')
    bad = deepcopy(frames['five'])
    bad['upper'] -= bad['scale']
    reject('stronger weight-five bound from wrong constant', overlap.replay, bad, 'five')
    bad = deepcopy(frames['all'])
    bad['positive'] = []
    reject('omission of all positive forms', overlap.replay, bad, 'all')
    bad = deepcopy(z)
    bad['squares'][0][-1] = -1
    reject('negative square weight', fourth.expand, bad)
    bad = deepcopy(z)
    bad['eq'][0] += 2**79
    reject('changed coefficient of a fourth-order row', fourth.verify, bad, rows)
    reject('absent square', fourth.verify, z, rows[:-1])
    c = family.family()
    c[7] = family.term(0)
    reject('missing triple', family.check, c)
    print('All primary checks and 12 rejection tests passed.', flush=True)


if __name__ == '__main__':
    main()
