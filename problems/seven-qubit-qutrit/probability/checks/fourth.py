"""Accumulate the four-copy certificate with unbounded integer weights."""
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent


def require(cond, message):
    if not cond:
        raise ValueError(message)


def expand(data):
    probes = data['squares']
    require(len(probes) == 110 and len(data['eq']) == 756, 'counts')
    buf = []
    for block, u, multiplier in probes:
        require(type(multiplier) is int and multiplier >= 0, 'square weight')
        require(type(block) is int and all(type(v) is int for v in u), 'probe')
        buf.append(' '.join(map(str, [block, len(u), *u])))
    with TemporaryDirectory() as tmp:
        binary = Path(tmp) / 'generate'
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3',
                        '-ftrapv', str(ROOT / 'fourth.cpp'), '-o', str(binary)], check=True)
        result = subprocess.run([binary], input=('\n'.join(buf)+'\n').encode('ascii'),
                                check=True, stdout=subprocess.PIPE)
    return result.stdout.splitlines()


def verify(data, rows):
    require(data['bits'] == 79, 'scale')
    norm = data['norm']
    scale = 2**79
    coeff = [-norm, -scale]
    coeff.extend(-w for w in data['eq'])
    coeff.extend(-w for _, _, w in data['squares'])
    require(len(coeff) == len(rows) == 868, 'row count')
    error = [0]*589
    for w, line in zip(coeff, rows):
        n, *terms = map(int, line.split())
        require(type(w) is int and len(terms) == 2*n, 'sparse row')
        for i, c in zip(terms[::2], terms[1::2]):
            require(0 <= i < len(error), 'moment index')
            error[i] += w*c
    lost = sum(map(abs, error))
    lower = 2401*norm - lost
    require(lower == data['lower'] and -61*scale < lower, 'trace inequality')
    require(sum(map(abs, data['eq'])) < 1200000*scale, 'error tolerance')
    require(-61*scale < 2401*norm < 0 and 200*lost < scale, 'margin')
    print('fourth trace', len(error), 'moments, loss', lost,
          'upper numerator', -lower, 'denominator', scale)


if __name__ == '__main__':
    certificate = json.loads((ROOT / 'fourth.json').read_bytes())
    verify(certificate, expand(certificate))
