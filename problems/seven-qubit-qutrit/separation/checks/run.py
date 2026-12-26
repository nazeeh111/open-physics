"""Build one layer at a time and verify all small-support cases."""
from collections import Counter
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from rows import exclude, require

SIZES = (1,5,8,35,69,203,300,376,191,90,27,16,4,3,1,1,0)


def encode(layer):
    return ''.join(' '.join(map(str, S))+'\n' for S in layer).encode()


def valid(S, n):
    return (len(S) == n and tuple(sorted(set(S))) == S and S[0] == 0
            and S[-1] < 128 and all((x^y).bit_count() >= 3
                                   for x in S for y in S if x < y))


def layers(exe):
    layer = [(0,)]
    for n in range(1, 17):
        require(len(layer) == len(set(layer)) == SIZES[n-1], 'class count')
        require(all(valid(S,n) for S in layer), 'invalid configuration')
        yield layer
        p = subprocess.run([exe, str(n)], input=encode(layer), capture_output=True,
                           check=True)
        info = list(map(int, p.stderr.split()))
        require(len(info) == 4 and info[:2] == [n,len(layer)], 'parent count')
        layer = [tuple(map(int, line.split())) for line in p.stdout.splitlines()]
        require(info[3] == len(layer), 'child count')
    require(not layer, 'extension beyond size 16')


def main():
    totals = Counter()
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as root:
        exe = Path(root)/'layers'
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3',
                        str(HERE/'layers.cpp'), '-o', str(exe)], check=True)
        for n, L in enumerate(layers(exe), 1):
            if n == 16:
                H = tuple(sorted(sum((t^((i&u).bit_count()%2)) << (i-1)
                                     for i in range(1,8))
                                 for u in range(8) for t in (0,1)))
                require(L == [H], 'Hamming representative')
                print('Size 16 is the Hamming support.', flush=True)
                continue
            row = Counter(exclude(S) for S in L)
            totals.update(row)
            print(n, len(L), dict(row), flush=True)
    require(totals == Counter(dimension=1316,cell=8,diagonal=4,exceptional=1),
            'outcomes')
    print('Verified all 1329 exclusions through size 15.', flush=True)


if __name__ == '__main__':
    main()
