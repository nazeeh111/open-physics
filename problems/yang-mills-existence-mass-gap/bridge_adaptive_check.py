"""Deterministic tests of angular terminal weights and lifted cube means."""
from itertools import product
from math import sin, cos, pi
from collections import Counter


def sphere(angles):
    f = 1.
    values = []
    for theta in angles:
        values.append(f * sin(theta))
        f *= cos(theta)
    values.append(f)
    return values


def sqdiff(a,b):
    return sum((x-y)**2 for x,y in zip(a,b))


def lifted(center, period, step):
    terms = Counter()
    for dx in product(range(-2*step,2*step+1), repeat=3):
        y = tuple(c+d for c,d in zip(center,dx))
        original = tuple(z % period for z in y)
        value = (sum((3*i+1)*z for i,z in enumerate(original)) % 17)**2
        terms[tuple(z % step for z in y)] += value
    return terms


def main():
    stats = dict(rotation=0, terminal=0, normalized=0, lifted=0, incorrect_seam=0)
    for n in range(1,6):
        for j in range(129):
            theta = tuple(pi*((i*19+j*7)%31)/60 for i in range(n))
            phi = tuple(pi*((i*23+j*11)%31)/60 for i in range(n))
            a,b = sphere(theta), sphere(phi)
            assert abs(sum(x*x for x in a)-1)<1e-12
            assert sqdiff(a,b) <= sqdiff(theta,phi)+1e-12
            stats['rotation'] += 1
            for i in range(n):
                w = sphere(theta[:i]+(pi/2,)+theta[i+1:])
                assert max(map(abs,w[i+1:])) < 1e-14
                stats['terminal'] += 1
    for t in (2,4,8,16):
        for H in (5*t+1,6*t-1):
            x = (H-1,0,1)
            h = (H,-H,0)
            xx = tuple(c+d for c,d in zip(x,h))
            s = 1
            while s<t:
                v,w = lifted(x,H,s), lifted(xx,H,s)
                u = sum(v.values())
                assert sum(v[tuple(a%s for a in alpha)] for alpha in product(range(t),repeat=3)) * s**3 == t**3*u
                stats['normalized'] += 1
                for a in product(range(s),repeat=3):
                    assert w[tuple((i+d)%s for i,d in zip(a,h))] == v[a]
                    stats['lifted'] += 1
                    stats['incorrect_seam'] += w[a] != v[a]
                s *= 2
    assert stats['incorrect_seam'] > 0
    print(stats)


if __name__ == "__main__":
    main()
