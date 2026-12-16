"""Dyadic filling counts and separated flux controls, standard library."""
from itertools import product
from random import Random
from fractions import Fraction as Q


def bit_path(H, rng):
    q = 1 << (H.bit_length()-1)
    word = []
    for i in range(q.bit_length()-1):
        for d in range(2):
            if rng.randrange(2):
                word.extend([d]*(1 << i))
    seen = set()
    for i in range(len(word)):
        while i and word[i-1] > word[i]:
            x = word[:i-1].count(0) % H
            y = word[:i-1].count(1) % H
            assert (x, y) not in seen
            seen.add((x, y))
            word[i-1], word[i] = word[i], word[i-1]
            i -= 1
    assert word == sorted(word)
    return len(seen)


def flux(H):
    def vertical(x, y):
        return int(y % H == 0 and 1 <= x % H <= H//2)

    values = {(x, y): vertical(x+1, y)-vertical(x, y)
              for x, y in product(range(H), repeat=2)}
    assert {p: a for p, a in values.items() if a} == {(0, 0): 1, (H//2, 0): -1}
    seen = set()
    total = Q(0)
    for r in range(1, H//8+1):
        square = set()
        for t in range(-r, r+1):
            for side in (-r, r+1):
                square.add((0, t % H, side % H))
                square.add((1, side % H, t % H))
        assert not seen.intersection(square)
        seen.update(square)
        assert len(square) == 4*(2*r+1)
        assert sum(vertical(r+1, y)-vertical(-r, y) for y in range(-r, r+1)) == 1
        total += Q(1, len(square))
    assert 12*total >= sum(Q(1, t) for t in range(1, H//8+1))
    return H//8


def counts(d, v, t):
    # A v-by-t panel at offset in a uniformly chosen v-box.
    hist = {}
    for z in product(range(v), repeat=d):
        for a, b in product(range(t), range(v)):
            p = (z[0]+a, z[1]+b, *z[2:])
            hist[p] = hist.get(p, 0)+1
    assert max(hist.values()) <= v*v
    assert len(hist) <= 4*t*v**(d-1)


if __name__ == "__main__":
    rng = Random(348272)
    n = sum(bit_path(H, rng) for H in (3, 4, 5, 8, 15, 30, 32, 37) for _ in range(40))
    m = sum(flux(H) for H in (8, 13, 16, 25, 32, 64, 97, 128))
    for d in (2, 3, 4, 5):
        for v in (1, 2, 4):
            for t in (v, 2*v, 3*v):
                counts(d, v, t)
    print(f"{n} directed crossings, {m} disjoint flux cycles, 36 panel counts")
