"""Standard-library exhaustive check of every admissible greedy choice.

Use Gaussian integers for both entries with one implicit common scale.
Compare coefficients by cross multiplication and remove phases without
computing square roots. No calls to the production solver or verifier.
"""
from collections import Counter
from itertools import product
from corners import G

ZERO, ONE = G(0), G(1)
MENU = [(ONE, 1), (G(0, 1), 1), (G(3, 4), 5)]


def norm(a):
    return a.r*a.r + a.i*a.i


def put(p, k, a):
    c = p.get(k, ZERO)+a
    if c == ZERO:
        p.pop(k, None)
    else:
        p[k] = c


def shift(k, j, e):
    return k[:j]+(k[j]+e,)+k[j+1:]


def word(m, indices, phases):
    p, q, denominator = {(0,)*m: ONE}, {}, 1
    for j, (z, factor) in zip(indices, phases, strict=True):
        a, b = {}, {}
        for k in p.keys() | q.keys():
            x, y = p.get(k, ZERO), q.get(k, ZERO)
            put(a, shift(k, j, 1), z*(x+y))
            put(b, shift(k, j, 1), z.bar()*(x+y))
            put(a, shift(k, j, -1), z*(x-y))
            put(b, shift(k, j, -1), z.bar()*(y-x))
        p, q = a, b
        denominator *= 2*factor
    return p, q, denominator**2


def degrees(p, m):
    return tuple(max((k[j] for k in p), default=0) for j in range(m))


def check(p, q, scale, d, stats):
    m = len(d)
    assert degrees(p, m) == degrees(q, m) == d
    if not sum(d):
        assert not q and set(p) == {(0,)*m} and norm(p[(0,)*m]) == scale
        stats['leaves'] += 1
        return
    choices = 0
    for j, h in enumerate(d):
        if not h:
            continue
        top = {k for k in p if k[j] == h}
        if not top or top != {k for k in q if k[j] == h}:
            continue
        pivot = min(top)
        x, y = p[pivot], q[pivot]
        if norm(x) != norm(y) or any(p[k]*y != q[k]*x for k in top):
            continue
        choices += 1
        a, b = {}, {}
        # For u^2 = x/y this is the peeled row times 2uy.
        for k in p.keys() | q.keys():
            left, right = y*p.get(k, ZERO), x*q.get(k, ZERO)
            put(a, shift(k, j, 1), left-right)
            put(b, shift(k, j, 1), right-left)
            put(a, shift(k, j, -1), left+right)
            put(b, shift(k, j, -1), left+right)
        check(a, b, 4*norm(y)*scale, shift(d, j, -1), stats)
    assert choices
    stats['choices'] += choices
    stats['branches'] += int(choices > 1)


def sweep(m, length):
    stats = Counter()
    for n in range(1, length+1):
        for order in product(range(m), repeat=n):
            for phases in product(MENU, repeat=n-1):
                p, q, scale = word(m, order, phases+(MENU[0],))
                d = degrees(p, m)
                stats['words'] += 1
                stats['shortened'] += int(sum(d) < n)
                stats['constants'] += int(not sum(d))
                assert sum(d) <= n and (n-sum(d)) % 2 == 0
                check(p, q, scale, d, stats)
    print(m, 'variables up to length', length, dict(stats))
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled.')
    a = sweep(2, 5)
    assert a['words'] == 3110 and a['shortened'] == 1884 and a['constants'] == 24
    b = sweep(3, 4)
    assert b['words'] == 2460
