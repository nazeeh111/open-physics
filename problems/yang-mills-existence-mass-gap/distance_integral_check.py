"""Exact controls for integrated sign reversal in posterior-distance, §§6--8."""
from fractions import Fraction as Q
from itertools import product
from math import prod

signs = list(product((-1, 1), repeat=4))
plus = signs[-1]
sites = (0, 1, 3, 7)


def opposite(s):
    return tuple(-x for x in s)


def integrated(s, bias):
    # Four frozen signs and three free spins, with a connected interaction.
    total = 0
    for v, w, z in product((-1, 1), repeat=3):
        frozen = prod(13 + s[i] * (i + 1) + s[i] * (v, w, z, z)[i] for i in range(4))
        total += frozen * (8 + v * w) * (7 + 2 * w * z) * (12 + bias * v + w - z)
    return total


def telescope(s, ref, W):
    parts = []
    for i in range(4):
        value = Q(1)
        for radius in (0, 1, 2, 4, 8):
            active = tuple(j for j in range(i) if sites[i] - sites[j] <= radius)
            if radius and active == old:
                continue
            old = active
            left = tuple(s[j] if j in active else ref[j] for j in range(4))
            right = left[:i] + (s[i],) + left[i + 1:]
            step = Q(W[right], W[left])
            parts.append((active + (i,), step / value))
            value = step
    assert W[ref] * prod(x for _, x in parts) == W[s]
    return parts


def checks(bias):
    W = {s: integrated(s, bias) for s in signs}
    ratios = {s: telescope(s, plus, W) for s in signs}
    flipped = {s: telescope(opposite(s), opposite(plus), W) for s in signs}
    support = [idx for idx, _ in ratios[plus]]
    common = 0
    wrong = 0
    factors = []
    for j, idx in enumerate(support):
        pair = {s: ratios[s][j][1] * ratios[opposite(s)][j][1] for s in signs}
        bad = {s: ratios[s][j][1] * flipped[s][j][1] for s in signs}
        for s in signs:
            t = tuple(-x if i in idx else x for i, x in enumerate(s))
            assert pair[s] == pair[t]
            common += 1
            wrong += bad[s] != bad[t]
        if len(idx) == 1:
            assert len(set(pair.values())) == 1
        factors.append((idx, pair, min(ratios[s][j][1] for s in signs) ** 2))
    assert wrong > 0
    mass = {s: Q(0) for s in signs}
    reversals = 0
    disconnections = 0
    for label in product((0, 1), repeat=len(factors)):
        connected = {0}
        for _ in range(4):
            for active, (idx, _, _) in zip(label, factors):
                if active and connected.intersection(idx):
                    connected.update(idx)
        def weight(s):
            return W[plus] ** 2 * prod((pair[s] - base if active else base)
                       for active, (_, pair, base) in zip(label, factors))
        for s in signs:
            val = weight(s)
            assert val >= 0
            mass[s] += val
            t = tuple(-x if i in connected else x for i, x in enumerate(s))
            assert weight(t) == val
            if val > 0:
                reversals += 1
                if 3 not in connected:
                    assert s[3] == t[3] and s[0] == -t[0]
                    disconnections += 1
    assert all(mass[s] == W[s] * W[opposite(s)] for s in signs)
    assert disconnections
    return common, wrong, reversals, disconnections


if __name__ == '__main__':
    results = [checks(bias) for bias in range(-3, 4)]
    print('common-reference symmetries, opposed-reference failures, '
          'positive-label reversals, target-preserving reversals')
    print(*map(sum, zip(*results)))
