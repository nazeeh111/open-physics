#!/usr/bin/env python3
"""Translation and alias checks on one deterministic SU(2) link field.

This exercises the project's actual 44-link observable and endpoint
orientation. Translation averaging a field is not a Wilson expectation.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path

base = Path(__file__).resolve().parent
fixture = base/"clover_section_check.py"
api = run_path(str(fixture))
times, inv, vertices = api["times"], api["conj"], api["LINKS"]
observable = api["measure"]
P = 12
rng = Random(4407)
field = {}
gauge = {}


def value(cache, key):
    if key not in cache:
        cache[key] = rng.choice(api["UNITS"])
    return cache[key]


def edge(a, b, transformed=False):
    a = tuple(z % P for z in a)
    b = tuple(z % P for z in b)
    v = value(field, tuple(sorted((a, b))))
    u = v if a < b else inv(v)
    if transformed:
        u = times(value(gauge, a), times(u, inv(value(gauge, b))))
    return u


def clover(t, x, sign=1, transformed=False):
    def site(a):
        return (t+sign*a[0], x+a[1], a[2], a[3])
    patch = {(a, b): edge(site(a), site(b), transformed) for a, b in vertices}
    return observable(patch)[2]


def run():
    assert len(vertices) == 44
    data = {}
    for t, x in product(range(P), repeat=2):
        y = clover(t, x)
        assert -y == clover(t, x, -1)
        assert y == clover(t, x, 1, True)
        data[t, x] = y
    assert len(set(data.values())) > P

    def pair(r, s):
        # Earlier time derivative contributes a minus under reflection.
        return -sum(v*data[(t+r) % P, (x+s) % P] for (t, x), v in data.items())/(P*P)

    # The physical anchor 2t0=4 and the opposite shift P-2t0=8.
    for s in range(P):
        assert pair(4, s) == pair(8, -s)
        assert pair(6, s) == pair(6, -s)
    assert pair(4, 0) != 0 and pair(4, 0) != pair(6, 0)
    assert any(pair(4, s) != pair(8, s) for s in range(P))
    # At the midpoint the exact projection of mode 3 (pi/2)
    # on the P-site circle is real. The six-site subgrid adds mode 9.
    a = [pair(6, s) for s in range(P)]
    c, s = (1, 0, -1, 0), (0, 1, 0, -1)
    projected = sum(y*c[k % 4] for k, y in enumerate(a))/P
    imag = sum(y*s[k % 4] for k, y in enumerate(a))/P
    subgrid = 2*sum(a[k]*c[k % 4] for k in range(0, P, 2))/P
    assert projected != 0 and imag == 0 and subgrid == 2*projected
    print("SU(2) clover on", len(data), "patches, each with", len(vertices), "links")
    print("Gauge and time reversal passed. Anchor", pair(4, 0), "midpoint", pair(6, 0))
    print("Spatial projection", projected, "subgrid with alias", subgrid)


if __name__ == "__main__":
    run()
