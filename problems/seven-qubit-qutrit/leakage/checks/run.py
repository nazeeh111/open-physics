"""Verify both energy estimates with only integer and rational arithmetic."""
from fractions import Fraction as F
from pathlib import Path
import json
import sys

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE))
import paired
import single
import small
from stabilizers import structures, require

# Strict lower bounds in millionths and strict upper bounds in thousandths.
LIMITS = {'parity4': (1172, 699), 'pair0': (169, 614),
          'pair1': (2030, 818), 'pair2': (567, 601), 'pair4': (177, 632)}
CASES = ['small', *LIMITS]


def read(name):
    require(name in CASES, 'certificate name')
    return json.loads((BASE / (name+'.json')).read_bytes())


def conclude(name, data, lo, hi=None):
    c, t, den = lo
    require(den > 0 and t >= 0, 'lower denominator or tail')
    lower = F(-c-t, den)
    print(name, 'lower', lower, flush=True)
    if name == 'small':
        z, a, b = data['cap']
        ratio = F(z*128, den)
        require((a, b) == (10, 9) and F(167, 10**6) < ratio < F(168, 10**6), 'A2 coefficient')
        require(lower > F(215, 10**6), 'global lower value')
        require(lower+ratio > F(1, 52**2), 'global comparison')
        print('A2 multiplier', ratio, flush=True)
        return
    c, t, scale = hi
    require(scale > 0 and t >= 0, 'upper denominator or tail')
    upper = F(c+t, scale)
    print(name, 'upper', upper, flush=True)
    a, b = LIMITS[name]
    require(lower > F(a, 10**6) and upper < F(b, 1000), 'table entry')
    m, n = (26, 30) if name == 'parity4' else (62, 77)
    require(0 < lower <= upper and n**2*lower > 1 and (m-1)**2*lower > upper,
            'tradeoff comparison')


def replay(name):
    data = read(name)
    if name == 'small':
        return conclude(name, data, small.lower(data))
    if name == 'parity4':
        return conclude(name, data, single.lower(4, data), single.upper(4, data))
    ctx = paired.model(int(name[-1]), data)
    return conclude(name, data, paired.lower(ctx, data), paired.upper(ctx, data))


def slopes():
    for m, n, k in ((4, 11, 5), (5, 16, 3)):
        require(1 < k*F(m-2, m)**2 and 1+F(462, n*n) < k, 'simplex thresholds')
    for c in (F(167, 10**6), F(168, 10**6)):
        B = 9*c-F(215, 10**6)
        require(B < 10*c*F(15, 17)**2 and B+F(1, 52**2) < 10*c, 'A2 thresholds')
    require(77**2 > 32 and 61**2 > 2*32, 'six local anticommutations')
    for name, (d, u) in LIMITS.items():
        m, n = (26, 30) if name == 'parity4' else (62, 77)
        require(n**2*d > 10**6 and (m-1)**2*d > 1000*u, 'energy thresholds')


def main():
    structures()
    slopes()
    names = sys.argv[1:] or CASES
    for name in names:
        print('Checking', name, flush=True)
        replay(name)
    print('Verified', len(names), 'energy certificates.', flush=True)


if __name__ == '__main__':
    main()
