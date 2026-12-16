#!/usr/bin/env python3
"""Independent finite controls for the conditional-localization source review.

The matrix experiments test transfer/reflection algebra. They do not estimate
a gauge-theory mass. The integer checks test nested-grid seam positions,
rounding, inherited reflections, and a failure when the margin is too large.
"""
from fractions import Fraction as F
from itertools import product

I = (1, 0, 0, 1)


def mul(a, b):
    return tuple(sum(a[2*i+k]*b[2*k+j] for k in range(2))
                 for i in range(2) for j in range(2))


def trace(t):
    return t[0]+t[3]


def transpose(t):
    return (t[0], t[2], t[1], t[3])


def power(t, n):
    return I if n == 0 else mul(t, power(t, n-1))


def charged(t, start, marks, length):
    out = I
    for i in range(start, start+length):
        u = marks.get(i, (1, 1, 1, 1))
        out = mul(out, tuple(a*b for a, b in zip(t, u)))
    return out


def spread(t, pos, marks, length, count):
    a = charged(t, pos, marks, length)
    return trace(power(mul(a, transpose(a)), count//2))


def offset_tests():
    count = 0
    # A forbidden offset lies strictly less than margin from one residue.
    # Across all prior reflections there are at most four such residues
    # per coordinate, regardless of how many previous levels were used.
    def choices(L, h, x, y):
        forbidden = set()
        for c in (x, -x, y, -y):
            forbidden.update((c+r) % L for r in range(1-2*h, 2*h))
        return set(range(L))-forbidden

    for h in range(1, 9):
        L = 16*h+5
        for x, y in product(range(L), repeat=2):
            available = choices(L, h, x, y)
            assert len(available) >= L-4*(4*h-1)
            u = min(available)
            for w in (x, y):
                for sign in (-1, 1):
                    assert 2*h <= (sign*w-u) % L <= L-2*h
            count += 1
    # A new tiling with width too small can lose every admissible offset.
    bad = next((x, y) for x, y in product(range(15), repeat=2)
               if not choices(15, 2, x, y))
    print("offset pairs", count, "short-width control", bad)

    count = 0
    for L in (9, 11, 31, 101):
        for n in (1, 3, 5, 27):
            for start in range(-2*L, 2*L):
                # Reflect around site seams s, all multiples of L.
                for i, j, k in ((-1, 0, 2), (3, 4, -5), (11, 77, 81)):
                    edges = [start, start+1]
                    for l in (i, j, k):
                        edges = [2*L*n*l-x for x in edges]
                    assert [x % L for x in edges] == [(-x) % L for x in (start, start+1)]
                    assert min(edges) % L == (-start-1) % L
                    count += 1
    print("reflected edge placements", count)


def chess_tests():
    # One periodic axis. Initial cells have length 15. The second
    # generation uses length 5. Offset zero is admissible throughout.
    # Constants and unused cells have normalized chessboard price one.
    cells, w, v = 4, 15, 5
    length = cells*w
    fine = length//v
    count = 0
    for t in ((4,1,1,3), (3,2,2,4), (2,1,1,7), (1,1,1,1)):
        z = trace(power(t, length))
        for m in ((1,2,3,5),(1,0,2,0),(0,3,1,1),(7,1,2,4)):
            for n in ((6,0,2,3),(0,7,0,0),(4,3,8,1)):
                for x, y in product((2,6,11),(w+1,w+2,w+6,w+7,w+11)):
                    a = charged(t, 0, {x: m, y: n}, length)
                    ra = spread(t, 0, {x:m}, w, cells)
                    rb = spread(t, w, {y:n}, w, cells)
                    assert trace(a)**cells <= ra*rb*z**(cells-2)
                    group = {}
                    for l in range(cells):
                        pos = l*w+(y-w if l%2==1 else w-1-(y-w))
                        group[pos] = n if l%2==1 else transpose(n)
                    assert trace(charged(t,0,group,length)) == rb
                    copies = [spread(t, v*(s//v), {s:u}, v, fine)
                              for s,u in group.items()]
                    assert len(set(copies)) == 1
                    assert rb**fine <= copies[0]**cells * z**(fine-cells)
                    # Original product controls each level once,
                    # with no loss of the second-level exponent.
                    assert trace(a)**fine <= (ra**(fine//cells) *
                        copies[0] * z**(fine-fine//cells-1))
                    count += 1
    bad = (0, 1, 0, 0)
    # The seam function forces opposite site bits on its two faces.
    # An untranslated product would assign zero probability incorrectly.
    assert trace(power(bad, 4)) == 0
    assert trace(power(mul(bad, transpose(bad)), 2)) == 1
    print("two-scale transfer tests", count, "orientation control passed")


def halo_tests():
    count = 0
    for J in (4, 6, 17, 30, 100):
        total = F(0)
        for m in range(80):
            total += F(J+m+6,3**m)
            assert total + 3 < 4*(J+5)
            count += 1
    print("terminal halo partial sums", count)


if __name__ == "__main__":
    offset_tests()
    chess_tests()
    halo_tests()

