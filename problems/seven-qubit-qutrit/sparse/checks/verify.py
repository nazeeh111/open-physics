"""Rebuild the independent support search, phase cover and determinant tests.
The audit has no dependency on the primary polynomial arithmetic."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from collections import Counter
from itertools import combinations
import argparse
import json
import os
import sys

AUDIT = Path(__file__).resolve().parent.parent/'audit'
sys.path.insert(0, str(AUDIT))
import tori
from tori import DATA, require
from interpreter import Reader
from endings import Last


def compile_program(folder, name):
    path = Path(folder)/name
    run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3', '-ftrapv',
         AUDIT/(name+'.cpp'), '-o', path], check=True)
    return path


def finish(length, words, cover):
    if length == 16:
        require(len(words) == 4966, 'second count')
        ref = DATA['sets']
        source = ''.join(' '.join(map(str, row))+'\n' for row in ref+words)
        result = run([cover], input=source, capture_output=True, text=True, check=True)
        n, *hist = map(int, result.stdout.split())
        require(len(hist) == 31 and all(hist) and n == sum(hist) == len(words),
                'isometric copies')
        print('Independent cover', n, hist, flush=True)
    else:
        require(length == 17 and len(words) == 2, 'second size 17 count')
        for S in words:
            require(len(set(S)) == len(S) == 17 and min(S) >= 0 and max(S) < 128,
                    'size 17 format')
            masses = tori.levels(S)
            require(len(masses) == 17 and len(masses[0]) == 2, 'size 17 nullity')
            edges = [(i, j) for i, j in combinations(range(17), 2)
                     if (S[i] ^ S[j]).bit_count() == 1 and
                     all(sum(p) == 8*(p[i]+p[j]) for p in zip(*masses))]
            require(edges, 'adjacent strings')
            print('17-point support', sorted(S), 'edge', S[edges[0][0]], S[edges[0][1]], 'mass 1/8')


def arrays():
    with TemporaryDirectory() as temp:
        binary = compile_program(temp, 'extend')
        cover = compile_program(temp, 'cover')
        for n in (16, 17):
            z = run([binary, str(n), '-1'], check=True, capture_output=True)
            counts = {16: (69, 1514, 63114, 100308, 33516, 1229, 3430, 3433, 4966),
                      17: (81, 2882, 229901, 1515192, 120187, 2292, 8476, 1027, 2)}
            t = z.stderr.split()
            require(tuple(map(int, t[3:8]+t[13:17])) == counts[n], 'second totals')
            words = [list(map(int, line.split())) for line in z.stdout.splitlines()]
            require(len(words) == int(z.stderr.split()[-1]), 'array count')
            print('Independent search', n, z.stderr.decode('ascii').strip(), flush=True)
            finish(n, words, cover)


def tests(exe):
    script = json.loads((AUDIT/'guide.json').read_bytes())
    require([(j, k) for j, k, _ in script] == [(i, h) for i, h, *_ in DATA['charts']],
            'guide domain')
    final = Last(exe)
    total = Counter()
    for j, k, steps in script:
        reader = Reader(j, k, steps, final)
        result = reader.run()
        print('Chart', j, k, result['end'], flush=True)
        total.update(result)
    require(total['end'] == 107 and final.results == {
        'transition': 5, 'signs': 9, 'five rows': 1, 'sectors': 1,
        'linear': 93, 'Plucker': 2}, 'independent totals')
    print('Branch audit', dict(total))
    print('Final audit', dict(final.results))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--stage', choices=('arrays', 'angles', 'planes', 'all'), default='all')
    stage = parser.parse_args().stage
    if stage in ('arrays', 'all'):
        arrays()
    if stage in ('angles', 'all'):
        tori.main()
    if stage in ('planes', 'all'):
        with TemporaryDirectory() as temp:
            tests(compile_program(temp, 'tensor'))
    print('Independent verification passed for', stage)


if __name__ == '__main__':
    main()
