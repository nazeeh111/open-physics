"""Exact controls for barycentric-ratio cubulation and reflected grid identities."""
from fractions import Fraction
from itertools import combinations, permutations, product


def cube_point(i, coords):
    nums = [coords[j] if j != i else 1 for j in range(5)]
    return tuple(Fraction(x, sum(nums)) for x in nums)


def test_faces():
    zero, tie, total = 0, 0, 0
    for i, j in permutations(range(5), 2):
        for scale in (1, 2, 4, 8):
            for ids in product(range(scale + 1), repeat=3):
                a = dict(zip(sorted(set(range(5)) - {i, j}),
                             [Fraction(k, scale) for k in ids]))
                shared = cube_point(i, {**a, j: 1})
                assert shared == cube_point(j, {**a, i: 1})
                tie += 1
                vanished = cube_point(i, {**a, j: 0})
                assert vanished[j] == 0
                for k in a:
                    assert vanished[k] / vanished[i] == a[k]
                zero += 1
                if len(set(ids)) > 1:
                    b = dict(zip(sorted(a), reversed([a[k] for k in sorted(a)])))
                    total += shared != cube_point(j, {**b, i: 1})
    assert total > 0
    return tie, zero, total


def test_dyadic_centers():
    levels = [[Fraction(2*k + 1, 2 * 2**p) for k in range(2**p)] for p in range(8)]
    count = 0
    for p, q in combinations(range(len(levels)), 2):
        for x, y in product(levels[p], levels[q]):
            assert abs(x - y) >= Fraction(1, 2 * 2**q)
            count += 1
    return count


def test_reflections():
    count, flipped = 0, 0
    for H in (2, 3, 4, 5):
        double = 2*H

        def fold(n):
            return min(n % double, double - (n % double))

        for i, j in combinations(range(4), 2):
            copies = {}
            for o in product(range(double), repeat=4):
                verts = [tuple(fold(n + a*(k == i) + b*(k == j))
                               for k, n in enumerate(o))
                         for a, b in ((0, 0), (1, 0), (1, 1), (0, 1))]
                assert len(set(verts)) == 4
                cross = (verts[1][i]-verts[0][i]) * (verts[3][j]-verts[0][j])
                assert cross in (-1, 1)
                lo = tuple(map(min, zip(*verts)))
                assert 0 <= lo[i] < H and 0 <= lo[j] < H
                copies[lo] = copies.get(lo, 0)+1
                count += 1
                flipped += cross < 0
            assert min(copies.values()) == 4 and max(copies.values()) == 16
            assert len(copies) == H*H*(H+1)**2
    assert 2*flipped == count
    return count, flipped


if __name__ == "__main__":
    print("tied/vanished/sensitive:", *test_faces())
    print("dyadic center comparisons:", test_dyadic_centers())
    print("folded plaquettes/reversed:", *test_reflections())
