#!/usr/bin/env python3
"""Damage one coefficient per input file, then test singular Schur steps."""
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import jordan
import tradeoff


def reject(fn, arg, name):
    try:
        fn(arg)
    except ValueError as e:
        print('Rejected', name, '-', e)
        return
    raise RuntimeError('Invalid input accepted for ' + name)


def main():
    for module, rank in [('tradeoff', tradeoff.psd), ('jordan', jordan.rank_psd)]:
        reject(rank, [[-1]], module + ' negative pivot')
        reject(rank, [[0, 1], [1, 0]], module + ' zero pivot and nonzero row')
        reject(rank, [[1, 2], [2, 3]], module + ' indefinite matrix')
        if rank([[1, 1], [1, 1]]) != 1 or rank([[0, 0], [0, 1]]) != 1:
            raise RuntimeError('rank-one control failed for ' + module)
        print('Both rank-one controls passed for', module)
    with tempfile.TemporaryDirectory() as root:
        for name, fn in [
            ('profile-grams', tradeoff.verify), ('moments', jordan.moments),
            ('jordan', lambda p: jordan.verify(p, (1, 1), (7, 5))),
            ('reinforced', lambda p: jordan.verify(p, (4, 3), (4, 1)))
        ]:
            path = Path(root) / (name + '.json')
            data = json.loads((HERE / path.name).read_text())
            data[0][1][0] += 1
            path.write_text(json.dumps(data))
            reject(fn, path, name + ' with one changed numerator')


if __name__ == '__main__':
    main()
