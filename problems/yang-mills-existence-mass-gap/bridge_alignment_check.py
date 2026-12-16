"""Coordinate tree counts and the skew score identity for SU(2)."""
from collections import defaultdict
from itertools import product


def congestion(q):
    points = list(product(range(q), repeat=3))
    load = defaultdict(int)
    expected = 0
    for r in points:
        for x in points:
            for j in range(3):
                if x[j]+1 == q:
                    continue
                face_count = 0
                for i in range(j):
                    for pos in range(min(x[i], r[i]), max(x[i], r[i])):
                        y = r[:i] + (pos,) + x[i+1:]
                        load[i, j, y] += 1
                        face_count += 1
                assert face_count <= 2*(q-1)
    for (i,j,y), value in load.items():
        a = y[i]+1
        # Root-target pairs on either side of the face in the running axis,
        # all root coordinates after this one free, earlier targets free.
        assert value == 2*a*(q-a)*q**2
        assert 2*value <= q*len(points)
        expected += 1
    return expected


def cross(i, j, k):
    return (0 if len({i,j,k}) != 3 else (2 if (i+1) % 3 == j else -2))


def score_test(a):
    d = range(3)
    energy = sum(x*x for x in a)
    b = [[sum(cross(i,j,k)*a[k] for k in d) for j in d] for i in d]
    assert sum(x*x for row in b for x in row) == 8*energy
    # The skew projection constant 4 is exact.
    assert sum((b[i][j]-b[j][i])**2 for i in d for j in d) == 32*energy


faces = sum(congestion(q) for q in (2,3,4,5))
triples = list(product(range(-3,4),repeat=3))
for t in triples:
    score_test(t)
print(faces, "coordinate-face congestions,", len(triples), "Casimir and skew checks.")
