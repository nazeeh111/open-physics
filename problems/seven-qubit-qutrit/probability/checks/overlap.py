"""Integer replay for the bounds on product overlap.

Matrix elements are in the product basis, with the closest product at
zero. A and B have ranks one and two. Keys label real parts of averaged
products of two matrix entries. No eigensolver or floating point is used.
"""
from fractions import Fraction as F
from math import comb, isqrt
from collections import Counter
from functools import lru_cache
from itertools import product
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent
POINTS = range(128)
SITES = tuple(1 << i for i in range(7))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def active(a, x):
    return x.bit_count() != 1 if a == 0 else x != 0


def add(poly, a, x, y, b, z, t, coeff=1):
    """Add the product R_a[x,y] R_b[z,t] after averaging."""
    if x & z != y & t or x | z != y | t:
        return
    if not (active(a, x) and active(a, y) and active(b, z) and active(b, t)):
        return
    if a > b:
        a, b, x, y, z, t = b, a, z, t, x, y
    s = (x & z).bit_count()
    u = ((x & y).bit_count() - s, (z & t).bit_count() - s)
    v = ((x & t).bit_count() - s, (z & y).bit_count() - s)
    v = tuple(sorted(v))
    if a == b:
        u = tuple(sorted(u))
        if a == 0 and v < u:
            u, v = v, u
    poly[a, b, s, u, v] += coeff


def identity(poly, lab, weight, mode):
    spin = mode != "all"
    if lab[0] in ('diag', 'comp'):
        require(mode == 'five', 'layer hypotheses')
        if lab[0] == 'diag':
            _, a, x = lab
            require(a in (0, 1) and x in POINTS, 'diagonal label')
            for z in POINTS:
                f = {2: 1, 6: -3}.get(z.bit_count(), 0)
                if f:
                    add(poly, 1, z, z, a, x, x, f*weight)
        else:
            _, x = lab
            require(x in POINTS, 'matrix label')
            for z in POINTS:
                f = {2: 1, 6: -3}.get(z.bit_count(), 0)
                if f:
                    add(poly, 1, x, z, 1, z, x, f*weight)
        return
    name, a, b, *args = lab
    require(a in (0, 1) and b in (0, 1), 'logical block')
    if name == 'spin':
        f, g, x = args
        require(mode == 'spin' or (f, g) == (0, 0), 'extra spin condition')
        require(spin and f in (0, 1) and g in (0, 1) and x in POINTS, 'spin')
        for y in POINTS:
            sign = (-1)**((y & (127 ^ g)).bit_count())
            add(poly, a, x, y, b, x ^ 127 ^ f, y ^ 127 ^ f, weight * sign)
        return
    m, i, j, x, z = args
    require(m in (0, 1, 2) and i in range(1 << m) and j in range(1 << m)
            and x in POINTS and z in POINTS and name in ('kl', 'm'), 'operator')
    for rest in range(0, 128, 1 << m):
        y, t = rest | i, rest | j
        if name == 'kl':
            add(poly, a, x, y, b, t, z, weight)
            if a == b:
                add(poly, 0, t, y, a, x, z, -weight)
        elif spin:
            add(poly, a, t, y, b, x, z, weight * (1 << m))
        else:
            add(poly, a, t, y, b, x, z, weight)
            add(poly, 0, t, y, b, x, z, -weight * (a + 1))
    if name == 'm' and spin and i == j:
        for t in POINTS:
            add(poly, 0, t, t, b, x, z, -weight * (a + 1))


@lru_cache(None)
def vectors(m, d, k, swap):
    """Coefficients in each layer of a particular phase sector."""
    n = 7 - m - d
    require(0 <= m and 0 <= d and 0 <= 2 * k <= n and swap in (0, 1),
            'sector label')
    slots = [[] for _ in range(n - 2*k + 1)]
    for r in range(1 << n):
        if any((r >> (2*i)) & 3 in (0, 3) for i in range(k)):
            continue
        x = (1 << m) - 1 + (r << (m+d))
        z = x ^ (((1 << n) - 1) << (m+d))
        if swap:
            z ^= 127
        sign = (-1)**sum((r >> (2*i)) & 1 for i in range(k))
        slots[r.bit_count()-k].append((x, z, sign))
    return slots


@lru_cache(None)
def entry(tag, c, e):
    kind, *args = tag
    if kind == 'prod':
        swap, m, d, k, a, b = args
    else:
        m, d, k = args
        swap = True
        a, b = (c[1], e[1]) if kind == 'vec' else (1, 1)
    require(a in (0, 1) and b in (0, 1), 'logical factor')
    layers = vectors(m, d, k, swap)
    i, j = c[0], e[0]
    require(0 <= i < len(layers) and 0 <= j < len(layers), 'layer')
    row = Counter()
    for (x, z, s), (y, t, r) in product(layers[i], layers[j]):
        if kind == 'prod':
            if swap:
                add(row, a, x, y, b, t, z, s*r)
            else:
                add(row, a, x, y, b, z, t, s*r)
        elif kind == 'vec':
            add(row, a, x, z, b, t, y, s*r)
        else:
            add(row, 1, x, y, 1, t, z, 2*s*r)
            add(row, 1, x, z, 1, t, y, -s*r)
    return tuple((p, v) for p, v in row.items() if v)


def positive(poly, label, v, weight):
    require(type(weight) is int and weight >= 0, 'negative multiplier')
    kind, *args = label
    if kind == 'max':
        a, i, j, r = args
        require(a in (0, 1) and 0 <= i <= 7 and 0 <= j <= 7 and
                max(0, i+j-7) <= r <= min(i, j) and not v, 'basis maximum')
        x = (1 << i) - 1
        z = ((1 << r) - 1) | (((1 << (j-r)) - 1) << i)
        add(poly, a, x, x, 0, 0, 0, weight)
        for b in (0, 1):
            add(poly, a, x, x, b, z, z, -weight)
    elif kind == 'trace1':
        a, i = args
        require(a in (0, 1) and 0 <= i <= 7 and not v, 'first layer')
        x = (1 << i) - 1
        add(poly, 0, 0, 0, a, x, x, 2*weight)
        for f in SITES:
            add(poly, 1, f, f, a, x, x, -weight)
    else:
        require(kind in ('prod', 'vec', 'red'), 'unknown positive form')
        require(all(len(c) == (3 if kind == 'vec' else 2) for c in v),
                'probe length')
        for c, e in product(v, repeat=2):
            mul = c[-1] * e[-1] * weight
            for idx, factor in entry(tuple(label), tuple(c[:-1]), tuple(e[:-1])):
                poly[idx] += factor * mul


def integral(x):
    if isinstance(x, list):
        return all(map(integral, x))
    return type(x) is int


EPS = F(32, 10**6)
LIMITS = {'all': 167729, 'spin': 119613, 'five': -254000}


def objective(poly, scale, mode):
    if mode == 'five':
        for x, y in product(POINTS, repeat=2):
            if x.bit_count() == 5:
                add(poly, 1, x, x, 0, y, y, -scale)
    else:
        for x in POINTS:
            add(poly, 0, 0, 0, 0, x, x, scale)


def root(a, i):
    """Upper bound on the square root of a layer trace."""
    if a:
        return (0, 17*EPS/4, F(9, 10), F(3, 2), F(11, 10), F(3, 4),
                F(51, 100), F(9, 25))[i]
    if i == 0:
        return F(9, 25)
    if i == 1:
        return F(0)
    return F(1) if i == 4 else 4*EPS/abs(i-4)


def defect(label):
    if label[0] not in ('diag', 'comp'):
        return 0
    a = 1 if label[0] == 'comp' else label[1]
    w = label[-1].bit_count()
    mass = min(a+1, root(a, w)**2)
    return (20 if label[0] == 'comp' else 40) * EPS * mass / comb(7, w)


def size(i, j, r):
    return comb(7, i) * comb(i, r) * comb(7-i, j-r)


def envelope(key):
    a, b, s, (u, r), (v, w) = key
    x, y, z, t = s+u+v, s+u+w, s+r+w, s+r+v
    f = root(a, x)*root(a, y)*root(b, z)*root(b, t)
    big = max(size(x, y, s+u)*size(z, t, s+r),
              size(x, z, s)*size(y, t, s),
              size(x, t, s+v)*size(y, z, s+w))
    return min(F(1), f / isqrt(big))


def replay(data, mode):
    require(data['condition'] == mode and mode in LIMITS, 'hypotheses')
    poly = Counter()
    scale = data['scale']
    require(type(scale) is int and scale > 0 and type(data['upper']) is int,
            'scalar coefficients')
    objective(poly, scale, mode)
    for x, z in product(POINTS, repeat=2):
        add(poly, 0, x, x, 0, z, z, -data['upper'])
    penalty = F(0)
    for label, w in data['identities']:
        require(integral([label[1:], w]), 'identity data')
        identity(poly, label, -w, mode)
        penalty += abs(w)*defect(label)
    for label, v, w in data['positive']:
        if label[0] == 'prod':
            require(type(label[1]) is bool, 'conjugation bit')
            tail = label[2:]
        else:
            tail = label[1:]
        require(integral([tail, v, w]), 'probe data')
        positive(poly, label, v, w)
    loss = sum(abs(v) * (envelope(key) if mode == 'five' else 1)
               for key, v in poly.items())
    top = data['upper'] + loss + penalty
    print(mode, len(data['identities']), len(data['positive']), len(poly),
          'loss', loss, 'penalty', penalty, 'upper', top, 'scale', scale, flush=True)
    require(1000000 * top < LIMITS[mode] * scale, 'upper bound')
    if mode == 'five':
        require(1000000*data['upper'] < -283863*scale and
                1000000*penalty < 2338*scale and 1000000*loss < 26920*scale,
                'separate margins')
    return loss


if __name__ == '__main__':
    for name in LIMITS:
        replay(json.loads((ROOT / (name + '.json')).read_text()), name)
