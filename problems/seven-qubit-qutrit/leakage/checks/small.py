"""Full seven-site twirl. A lower bound on the defect if A_2 is at least 9/10."""
from collections import Counter
from single import parse, profile, positive, check, fold, fourier, repname


def lower(data, observe=None):
    row = Counter()
    for lab, v, c in data['tests']:
        check(type(c) is int and c > 0, 'probe multiplier')
        positive(0, row, lab, v, 128*c)
    weight = 0
    for name, c in data['neg']:
        profile(0, name)
        check(type(c) is int and c > 0, 'defect multiplier')
        weight += c
        _, b = parse(0, name)
        row[fold((), b)] += 128*c
        for v, y in fourier(b, 0).items():
            row[fold((), v)] -= 3*c*y
    z, d, n = data['cap']
    check(type(z) is int and z > 0 and
          type(d) is int and type(n) is int and (d, n) == (10, 9), 'A2 multiplier')
    unit = fold((), (0,)*7)
    row[unit] -= 128*z*n
    row[fold((), (0,)*5 + (3, 3))] += 128*z*d*189
    row.pop(None, None)
    if observe is not None:
        for name, value in sorted((repname(k), t) for k, t in row.items() if t):
            observe(name, value)
    c0 = row.pop(unit, 0)
    tail = sum(abs(v) for v in row.values())
    check(weight > 0 and c0 + tail < 0, 'no positive lower bound')
    return c0, tail, 128*weight
