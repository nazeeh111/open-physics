"""Face incidence checks for coordinate trees and their crossing edges."""
from collections import Counter
from itertools import product
from fractions import Fraction as F


def gauge_faces(x, j, lo):
    stages = [i for i in range(j-1, -1, -1) for _ in range(x[i]-lo[i])]
    now = list(x)
    for i in range(j):
        now[i] = lo[i]
    faces = []
    for i in stages:
        assert all(now[k] == lo[k] for k in range(i))
        faces.append((tuple(now), i, j))
        now[i] += 1
    assert tuple(now) == x
    assert all(z[j] == x[j] for z, _, _ in faces)
    assert len(faces) == len(set(faces))
    return faces


def geometry(shape):
    origin = (0,)*4
    q = min(shape)
    assert max(shape) <= 2*q
    internal = Counter()
    side = Counter()
    all_sites = list(product(*(range(t) for t in shape)))
    size = 0
    for x in all_sites:
        for i in range(4):
            if x[i]+1 == shape[i]:
                continue
            faces = gauge_faces(x, i, origin)
            assert len(faces) <= 6*q
            internal.update(faces)
            for j in range(4):
                if j != i and x[j] in (0, shape[j]-1):
                    for face in faces:
                        side[(j, x[j], face)] += 1
            size += 1
    assert max(internal.values()) <= (2*q)**3
    assert max(side.values()) <= (2*q)**2
    crossing = 0
    for x in all_sites:
        for i in range(4):
            if x[i] != shape[i]-1:
                continue
            now = [0]*4
            now[i] = x[i]
            lo = [0]*4
            lo[i] = shape[i]
            faces = []
            for j in range(3, -1, -1):
                if j == i:
                    continue
                for _ in range(x[j]):
                    faces.append((tuple(now), min(i, j), max(i, j)))
                    faces.extend(gauge_faces(tuple(now), j, origin))
                    now[i] += 1
                    faces.extend(gauge_faces(tuple(now), j, lo))
                    now[i] -= 1
                    now[j] += 1
            assert tuple(now) == x
            assert len(faces) == len(set(faces))
            assert len(faces) <= 6*q*(12*q+1)
            crossing += 1
    return size, crossing


def main():
    sizes = [geometry(s) for s in ((2, 2, 2, 2), (3, 4, 4, 6), (6, 5, 4, 3))]
    print("Internal and crossing outputs:", tuple(map(sum, zip(*sizes))))
    q, t, r = F(1, 8), F(-1, 2), F(-1, 4)
    precision = 1+t+2*q
    assert t+4*q == 0
    assert precision == F(3, 4) and precision-4*q == F(1, 4)
    assert r-2*q == t and 1+t-q == F(3, 8)
    assert 2+(t-q)/2 == F(27, 16)
    print("All scale balances verified")


if __name__ == "__main__":
    main()
