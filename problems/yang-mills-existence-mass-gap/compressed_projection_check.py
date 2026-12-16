#!/usr/bin/env python3
"""Exact controls on the projected path comparison and theta graphs."""
from collections import Counter
from itertools import product
from fractions import Fraction as Q
from random import Random


def theta(side, length, stats):
    labels = {}
    gadgets = 0
    for z in range(side):
        for a in range(0, side-length-1, length+2):
            for b in range(0, side-5, 6):
                vertices = {(a+x,b+y,z) for x in range(length+1) for y in (0,2,4)}
                vertices |= {(a+x,b+y,z) for x in (0,length) for y in (1,3)}
                assert len(vertices) == 3*length+7
                assert labels.keys().isdisjoint(vertices)
                for v in vertices:
                    labels[v] = ('theta',gadgets)
                gadgets += 1
    columns = 0
    for x,y in product(range(side),repeat=2):
        if (x,y,0) not in labels:
            for z in range(side):
                assert (x,y,z) not in labels
                labels[x,y,z] = ('row',x,y,int(z >= side//2))
            columns += 1
    counts = Counter()
    for x, label in labels.items():
        for j in range(3):
            y = tuple((u+int(j == k)) % side for k,u in enumerate(x))
            if labels[y] == label:
                counts[label] += 1
    assert all(counts['theta',j] == 3*length+8 for j in range(gadgets))
    assert sum(counts.values()) == side**3+gadgets-2*columns
    stats['induced theta graphs'] += gadgets
    stats['vertical columns'] += columns


def conditional(stats):
    rng = Random(19)
    for n in range(2, 8):
        for _ in range(20):
            # A finite weighted analogue of the centered derivative estimate.
            raw = [rng.randint(-8,8) for _ in range(n-1)]
            raw.append(-sum(raw))
            w = [rng.randint(1,40) for _ in range(n)]
            mean = Q(sum(x*a for x,a in zip(w,raw)),sum(w))
            var = sum(x*(a-mean)**2 for x,a in zip(w,raw))
            energy = sum(x*a*a for x,a in zip(w,raw))
            assert var*max(w) >= energy*min(w)
            stats['centered derivatives'] += 1
    for j in range(1, 129):
        zeta = Q(j,129)
        r = (1-zeta)/(1+zeta)
        assert 1-r*r >= zeta
        assert (1-r)/(1+r) == zeta
        assert 4/zeta**3+1/zeta <= 5/zeta**3
        stats['projected coefficients'] += 1


if __name__ == '__main__':
    stats = Counter()
    for length in (4,9,15):
        for h in (length+2,2*length+5,3*length+8):
            theta(h,length,stats)
    conditional(stats)
    print(sorted(stats.items()))
