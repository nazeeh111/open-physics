#!/usr/bin/env python3
"""Regenerate the normalized weighted curves and check their embedded coordinates."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
import json
from pathlib import Path
from sys import argv
from examples import B, require
from profile import side, norm, solve

here = Path(__file__).resolve().parent
tex = here.parent if here.parent.name != 'anc' else here.parent.parent


def decimal(x):
    x = F(x)
    return D(x.numerator)/x.denominator


def curve(rows, shift):
    bounds = norm(rows, dict(norms=0, nodes=0, leaves=0, depth=0))
    log_norm = decimal(F(sum(bounds), 4*B))
    coords = []
    for i in range(161):
        t = D(i)/16
        value = (-t-log_norm).exp()
        for a, b, m in rows:
            square = (t-decimal(a))**2+decimal(b)**2
            value *= square.sqrt()**m
        require(0 <= value <= 1 + D(1)/10**13)
        x = shift + D(18)*t
        y = D(22) + D(83)*value
        coords.append(f'({x:.3f},{y:.4f})')
    return '\n'.join('  '+' '.join(coords[j:j+5]) for j in range(0, len(coords), 5))


def paths():
    data = json.loads((here/'example.json').read_text())
    counts = solve(data)['selected_counts']
    out = ['% Coordinates in points from software/plot.py.']
    for key, offset in [('A', 22), ('B', 238)]:
        rows = side(data[key])
        selected = tuple((a, b, 2*p) for (a, b, _), p in zip(rows, counts[key]) if p)
        for group, style in [(rows, 'pCurve'), (selected, 'pDash')]:
            out += [r'\draw[' + style + '] plot coordinates {',
                    curve(group, offset), '};']
    return '\n'.join(out)+'\n'


if __name__ == '__main__':
    with localcontext() as context:
        context.prec = 52
        output = paths()
    if argv[1:] == ['--print']:
        print(output, end='')
    else:
        require(len(argv) == 1)
        require(output == (tex/'weighted-paths.tex').read_text())
        print('Verified 644 plot coordinates from the complex example.')
