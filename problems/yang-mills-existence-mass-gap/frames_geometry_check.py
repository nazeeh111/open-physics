#!/usr/bin/env python3
"""Exact discrete controls for adaptive gauge frames and winding obstructions."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random


def digital(tests):
    for length in (1, 2, 4, 8):
        # In the lift x=0, y=e_axis, z common to both supports.
        for axis in range(3):
            v = tuple(int(i == axis) for i in range(3))
            counts = [Counter() for _ in range(length+1)]
            for z in product(range(-length, length+1), repeat=3):
                if max(abs(i-j) for i, j in zip(v, z)) > length:
                    continue
                prev = None
                for j in range(length+1):
                    a = tuple(j*x//length for x in z)
                    b = tuple(w+j*(x-w)//length for x, w in zip(z, v))
                    assert sum(abs(x-y) for x, y in zip(a, b)) <= 1
                    if prev:
                        for u, w in zip(prev, (a, b)):
                            assert max(abs(x-y) for x, y in zip(u, w)) <= 1
                        tests['short comparison loops'] += 1
                    prev = a, b
                    counts[j][a] += 1
                assert a == b == z
            for j in range(1, length+1):
                assert max(counts[j].values())*j**3 <= 8*length**3
                tests['multiplicity inequalities'] += 1


def axial(tests):
    for n in range(5, 14):
        for winding in (1, 2, 3):
            a = {(x, y): -winding*y for x in range(n) for y in range(n)}
            b = {(x, y): winding*x*n*int(y == n-1) for x in range(n) for y in range(n)}
            rng = Random(n+winding)
            shift = {z: rng.randint(-n*n, n*n) for z in a}
            for mode in range(2):
                if mode:
                    for x, y in a:
                        a[x,y] += shift[x,y]-shift[(x+1)%n,y]
                        b[x,y] += shift[x,y]-shift[x,(y+1)%n]
                        a[x,y] -= n*n*((a[x,y]+n*n//2)//(n*n))
                        b[x,y] -= n*n*((b[x,y]+n*n//2)//(n*n))
                defects = {}
                for x, y in a:
                    flux = a[x,y]+b[(x+1)%n,y]-a[x,(y+1)%n]-b[x,y]
                    assert (flux-winding) % (n*n) == 0
                    defects[x,y] = (flux-winding)//(n*n)
                    tests['axial faces'] += 1
                assert sum(defects.values()) == -winding
                if not mode:
                    assert defects[n-1,n-1] == -winding
                tests['total charges'] += 1


def ball_growth(tests):
    # Each nested chain consists of balls whose side radii grow, with
    # intervening mergers into containing balls.  Use a fixed adjacent
    # pair of plaquette centers.  Integrating the one-sided edge charge
    # over the radius on the complete chain costs at most one.
    rng = Random(3)
    for _ in range(400):
        center = [Q(0),Q(0)]
        radius = Q(1)
        a = (rng.randint(-5, 5),rng.randint(-5, 5))
        b = (a[0]+1,a[1])
        duration = Q(0)
        for _ in range(10):
            d1 = max(abs(c-x) for c, x in zip(center, a))
            d2 = max(abs(c-x) for c, x in zip(center, b))
            delta = Q(rng.randint(1,6),7)
            duration += max(0, min(radius+delta, d2)-max(radius,d1))
            radius += delta
            previous = radius-d1
            absorb = Q(rng.randint(0,8),7)
            radius += absorb
            center = [c+rng.choice((-1,0,1))*absorb for c in center]
            assert radius-max(abs(c-x) for c,x in zip(center,a)) >= previous
            tests['merge margins'] += 1
        assert duration <= 1
        tests['charge intervals'] += int(duration > 0)


if __name__ == '__main__':
    stats = Counter()
    digital(stats)
    axial(stats)
    ball_growth(stats)
    print(sorted(stats.items()))
