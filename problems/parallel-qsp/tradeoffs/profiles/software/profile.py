#!/usr/bin/env python3
"""Certified log intervals for the two-list endpoint minimum.

Use python3 -BSO profile.py input.json or python3 -BSO profile.py --check.
The input has fields A and B. Each row is [real, imaginary, multiplicity].
Coordinates are integers or strings representing exact rational numbers.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
import json
from math import comb, lcm
from pathlib import Path

from examples import B, ceil, interval, logarithm, plus, times


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique_object(pairs):
    out = {}
    for key, value in pairs:
        require(key not in out, "duplicate JSON key")
        out[key] = value
    return out


def coordinate(value):
    require(type(value) in (int, str), "expected an integer or a rational string")
    return F(value)


def side(data):
    require(type(data) is list, "a list of sites is required")
    sites = []
    for row in data:
        require(type(row) is list and len(row) == 3, "expected [real,imaginary,count]")
        a, b = map(coordinate, row[:2])
        m = row[2]
        require(type(m) is int and m > 0, "expected a positive integer multiplicity")
        sites.append((a, b, m))
    return tuple(sites)


def add(a, b):
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
            for i in range(max(len(a), len(b)))]


def multiply(a, b):
    product = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            product[i + j] += x * y
    return product


def derivative(sites, end):
    """Positive rescaling of the Bernstein coefficients on [0,end]."""
    den, num = [F(1)], [F(-1)]
    for a, b, m in sites:
        line = [-a, end - a]
        square = add(multiply(line, line), [b*b, 2*b*b, b*b])
        term = multiply([m, m], line)
        num = add(multiply(num, square), multiply(den, term))
        den = multiply(den, square)
    degree = len(num) - 1
    row = [value / comb(degree, i) for i, value in enumerate(num)]
    common = lcm(*(v.denominator for v in row))
    return tuple(v.numerator * (common // v.denominator) for v in row)


def halves(row):
    """Midpoint de Casteljau steps, scaling both children by 2^degree."""
    left, right = [], []
    while row:
        k = len(row) - 1
        left.append(row[0] << k)
        right.append(row[-1] << k)
        row = tuple(a + b for a, b in zip(row, row[1:]))
    return tuple(left), tuple(reversed(right))


def score(sites, low, high):
    """Bound twice the log value. None denotes identically zero on this leaf."""
    result = interval(-2 * low)
    for a, b, m in sites:
        q = max((low - a)**2, (high - a)**2) + b*b
        if not q:
            return None
        result = plus(result, times(m, logarithm(q)))
    return result


def norm(sites, stats):
    """Enclose twice the log weighted maximum of the indicated monic product."""
    if not sites:
        return 0, 0
    end = 2 * sum(m for a, b, m in sites)
    sign = derivative(sites, end)
    lower = None
    sample = {}
    def examine(x):
        nonlocal lower
        if x not in sample:
            sample[x] = score(sites, x, x)
        value = sample[x]
        if value is not None:
            lower = value[0] if lower is None else max(lower, value[0])
        return value

    # A nonzero sample initializes the lower bound even if both endpoints are zeros.
    for j in range(len(sites) + 1):
        examine(F(j * end, len(sites) + 1))
        if lower is not None:
            break
    require(lower is not None, "no nonzero sample")
    upper = lower
    stats['norms'] += 1
    stack = [(F(0), F(end), sign, 0)]
    tol = B // 10**14
    while stack:
        left, right, row, depth = stack.pop()
        stats['depth'] = max(stats['depth'], depth)
        stats['nodes'] += 1
        if min(row) >= 0 or max(row) <= 0:
            best = examine(right if min(row) >= 0 else left)
            require(best is not None, "zero monotone maximum")
            upper = max(upper, best[1])
            stats['leaves'] += 1
            continue
        mid = (left + right) / 2
        here = examine(mid)
        if here is not None:
            require(here[1] - here[0] <= tol,
                    "fixed log precision insufficient for this input")
        bound = score(sites, left, right)
        require(bound is not None, "zero-width interval")
        if bound[1] <= lower + tol:
            upper = max(upper, bound[1])
            stats['leaves'] += 1
        else:
            require(depth < 4096, "depth limit, no certificate")
            lo, hi = halves(row)
            stack.append((mid, right, hi, depth + 1))
            stack.append((left, mid, lo, depth + 1))
    require(0 <= upper - lower <= tol, "fixed log precision insufficient")
    return lower, upper


def allocations(sites, target):
    """Enumerate all integral vectors in the box of prescribed sum."""
    suffix = [0] * (len(sites) + 1)
    for i in range(len(sites) - 1, -1, -1):
        suffix[i] = suffix[i + 1] + sites[i][2]
    stack = [(0, target, ())]
    while stack:
        i, left, prefix = stack.pop()
        if i == len(sites):
            require(left == 0, "invalid terminal sum")
            yield prefix
            continue
        m = sites[i][2]
        for take in range(min(m, left), max(0, left - suffix[i+1]) - 1, -1):
            stack.append((i+1, left-take, prefix+(take,)))


def solve(raw):
    """Use only the total length to couple the two separate optimizations."""
    require(type(raw) is dict and set(raw) == {'A', 'B'}, "expected fields A and B")
    a, b = side(raw['A']), side(raw['B'])
    j, k = (sum(m for x, y, m in z) for z in (a, b))
    total = j+k
    require(total % 2 == 1, "combined length must be odd")
    d = (total-1)//2
    stats = dict(nodes=0, leaves=0, depth=0, norms=0, selections=0, count_pairs=0)
    den = plus(norm(a, stats), norm(b, stats))
    base = plus(times(2, logarithm(2)), times(-1, den))

    def pick(sites, target):
        lo, hi, best = None, None, None
        for counts in allocations(sites, target):
            stats['selections'] += 1
            rows = tuple((x, y, 2*u) for (x, y, m), u in zip(sites, counts) if u)
            low, high = norm(rows, stats)
            lo = low if lo is None else min(low, lo)
            if hi is None or high < hi:
                hi, best = high, counts
        require(lo is not None, "infeasible side")
        return (lo, hi), best

    lower, upper, witness = None, None, None
    for size in range(max(0, d-k), min(j, d) + 1):
        av, ac = pick(a, size)
        bv, bc = pick(b, d-size)
        stats['count_pairs'] += 1
        low, high = plus(base, av, bv)
        lower = low if lower is None else min(low, lower)
        if upper is None or high < upper:
            upper, witness = high, {'A': list(ac), 'B': list(bc)}
    # Current endpoints represent 2 log(C²) in units 2^-128.
    unit = 10**12
    left, right = lower * unit // (2*B), ceil(upper * unit, 2*B)
    require(0 <= right - left <= 2, "log enclosure too wide")
    require(2*stats['leaves']-stats['norms'] == stats['nodes'], "incomplete search")
    require(sum(sum(row) for row in witness.values()) == d, "invalid witness")
    return {'length': total, 'log_C_squared_times_10^12': [left, right],
            'selected_counts': witness, 'stats': stats}


def exact_check():
    # Independent real gap bisection in examples.py, without a Bernstein derivative.
    from examples import profile
    tests = [
        (['.278464542761074'], []),
        (['.278464542761074'], ['.556929085522148']*2),
        (['.147283932748766', '1.472770771447129'], ['.2']),
        ([0, 1, 1, 3, 3], []),
        ([-7, 4, 5], [-4, 1]),
        ([2**60, 0, 3], [-2**53, 1]),
        ([0, 2, 3], [4, 5, 6, 8])]
    for a, b in tests:
        data = {'A': [[z, 0, 1] for z in a], 'B': [[z, 0, 1] for z in b]}
        bounds = solve(data)['log_C_squared_times_10^12']
        lo, hi = profile(list(map(F, a)), list(map(F, b)))
        require(bounds[0]*B <= hi*10**12 and bounds[1]*B >= lo*10**12,
                "independent real intervals disjoint")
    print('Real cross-checks', len(tests))
    data = {'A': [['1/4', '1/3', 3], ['7/5', '1/40', 2]],
            'B': [['-2/7', 0, 1], ['3/2', '-1/9', 3]]}
    original = solve(data)
    for row in data['A'] + data['B']:
        row[1] = str(-F(row[1]))
    require(original == solve(data), "conjugation")
    mirror = solve({'A': data['B'], 'B': data['A']})
    require(original['log_C_squared_times_10^12'] == mirror['log_C_squared_times_10^12'],
            "swapping sides")
    print('Complex profile', json.dumps(original, sort_keys=True))
    repeated = solve({'A': [[0, 0, 65537]], 'B': []})
    print('Repeated zero', json.dumps(repeated, sort_keys=True))
    m = 65537
    truth = plus(logarithm(2), interval(1), times(m-1, logarithm(m-1)),
                 times(-m, logarithm(m)))
    lo, hi = repeated['log_C_squared_times_10^12']
    require(lo*B <= truth[1]*10**12 and hi*B >= truth[0]*10**12, "one-site formula")
    bad = [{}, {'A': [], 'B': []}, {'A': [[0, 0, True]], 'B': []},
           {'A': [[0.1, 0, 1]], 'B': []}, {'A': [[0, 1, 2]], 'B': []}]
    for data in bad:
        try:
            solve(data)
        except ValueError:
            continue
        raise ArithmeticError("invalid profile accepted")
    try:
        json.loads('{"A":[],"B":[],"A":[[1,0,1]]}', object_pairs_hook=unique_object)
    except ValueError:
        pass
    else:
        raise ArithmeticError("duplicate key accepted")
    print('Rejected requests', len(bad)+1)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path, nargs='?')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.check == bool(args.input):
        parser.error('choose --check or a JSON input file')
    if args.check:
        exact_check()
    else:
        print(json.dumps(solve(json.loads(args.input.read_text(), object_pairs_hook=unique_object)), indent=2))
