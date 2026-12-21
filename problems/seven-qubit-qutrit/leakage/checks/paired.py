"""Exact weighted defect bounds on a two-check Pauli quotient."""
from collections import defaultdict
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE if (HERE / 'stabilizers.py').is_file() else HERE.parent.parent / 'checks'
sys.path.insert(0, str(SOURCE))
from stabilizers import N, canonical, symmetry, classes, require, gram, walsh, parity


def model(case, data):
    masks, low = canonical(case)
    gens, tau = symmetry(data, masks, low)
    for x, w in data['neg']:
        require(type(x) is int and 0 <= x < N and low[x] and
                type(w) is int and w > 0, 'defect must have a low-weight representative')
    require(bool(data['neg']), 'no weighted defects')
    return masks, gens, tau


def lower(context, data, observe=None):
    masks, gens, tau = context
    idx, n = classes(gens, masks)
    coeff = [0]*(n+1)  # The last bin collects identically zero moments.
    rotated = {'A': [], 'C': [], 'H': []}
    plain = []
    for mode, ids, vals in data['tests']:
        require(mode in ('A', 'B', 'C', 'H') and len(ids) == N and
                all(type(t) is int and 0 <= t < len(vals) for t in ids), 'test family')
        k = len(vals[0])
        require(k > 0 and all(len(v) == k and all(type(x) is int for x in v)
                              for v in vals), 'integer probes')
        rows = [tuple(vals[t]) for t in ids]
        W = gram(rows)
        if mode in rotated:
            rotated[mode].append(W)
        if mode == 'B':
            plain.append((1024, *W))
        if mode == 'H':
            plain.append((-1024, *W))
        if mode == 'C':
            f = list(zip(*(walsh(c) for c in zip(*rows))))
            T = [f[j] for j in masks]
            plain.extend([(-3, *gram(T)), (-3072, *W), (64, *gram(rows, T))])
    for x, w in data['diag']:
        require(type(x) is int and 0 <= x < N and type(w) is int and w >= 0,
                'square multiplier')
        coeff[idx[x][x]] += 1024*w
    for scale, a, b, G in plain:
        for x, y in enumerate(a):
            h = G[y]
            for j, z in zip(idx[x], b):
                coeff[j] += scale*h[z]
    for mode, terms in rotated.items():
        if not terms:
            continue
        for x in range(N):
            row = [0]*N
            for a, b, M in terms:
                for t, j in enumerate(b):
                    row[t] += M[a[x ^ t]][j]
            w = walsh(row)
            if mode == 'A':
                for y, j in enumerate(idx[x]):
                    coeff[j] += 32*tau[x ^ y]*w[masks[y]]
            else:
                scale = 256 if mode == 'C' else 96
                for y, j in enumerate(idx[x]):
                    coeff[j] += scale*w[masks[y]]
    weight = 0
    for x, mul in data['neg']:
        coeff[idx[x][x]] += 1024*mul
        for j, t in enumerate(idx[0]):
            coeff[t] -= 96*mul*parity[j & masks[x]]
        weight += mul
    require(idx[0][0] == 0, 'unit')
    if observe is not None:
        for j, t in enumerate(coeff[:-1]):
            observe(j, t)
    tail = sum(map(abs, coeff[1:-1]))
    require(coeff[0]+tail < 0, 'no positive lower bound')
    return coeff[0], tail, 1024*weight


def orbits(gens):
    indices = [None]*N
    count = 0
    for x in range(N):
        if indices[x] is not None:
            continue
        todo = [x]
        indices[x] = count
        count += 1
        for a in todo:
            for g in gens:
                v = g[a]
                if indices[v] is None:
                    indices[v] = indices[x]
                    todo.append(v)
                require(indices[v] == indices[x], 'overlapping label orbits')
    return indices, count


def upper(context, data, observe=None):
    masks, gens, tau = context
    label, n = orbits(gens)
    coef = [0]*n

    def square(x, w):
        coef[label[x]] += 32*w

    def fourier(x, w, spin=False):
        for j, t in enumerate(label):
            coef[t] += w*parity[masks[x] & j]*(tau[j] if spin else 1)

    def defect(x, w):
        square(x, -w)
        fourier(x, 3*w)

    total = 0
    for x, w in data['neg']:
        total += w
        defect(x, w)
    for k, *args, w in data['upper']:
        require(type(w) is int and w > 0 and len(args) == 1 + (k == 'anti') and
                all(type(t) is int and 0 <= t < N for t in args), 'upper multiplier')
        x = args[0]
        if k == 'sq':
            square(x, w)
        elif k == 'cap':
            square(0, w)
            square(x, -w)
        elif k == 'F':
            fourier(x, w)
        elif k == 'J':
            fourier(x, w, True)
        elif k == 'rank':
            defect(x, w)
        elif k == 'mixed':
            square(0, w)
            square(x, w)
            fourier(x, -2*w)
        elif k == 'zero':
            fourier(0, w)
            fourier(x, -w)
        elif k == 'anti':
            y = args[1]
            require(parity[masks[x] & y] == -1, 'anticommuting pair')
            square(0, w)
            square(x, -w)
            square(y, -w)
        else:
            raise ValueError('upper probe')
    if observe is not None:
        for j, v in enumerate(coef):
            observe(j, v)
    return coef[0], sum(max(0, v) for v in coef[1:]), 32*total
