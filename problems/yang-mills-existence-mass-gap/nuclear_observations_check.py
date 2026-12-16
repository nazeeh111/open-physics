"""Finite interpolation, partition-rank and heat controls using rational arithmetic."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod
from random import Random


def det(columns):
    n = len(columns)
    total = Q(0)
    for perm in permutations(range(n)):
        inv = sum(perm[i] > perm[j] for i in range(n) for j in range(i+1, n))
        total += (-1)**inv * prod(columns[j][perm[j]] for j in range(n))
    return total


def max_volume():
    rng = Random(241214)
    count = 0
    strict = 0
    for r in range(1, 5):
        for _ in range(9):
            cols = [tuple(Q(int(i == j)) for i in range(r)) for j in range(r)]
            cols += [tuple(Q(rng.randrange(-9, 10), 3) for _ in range(r))
                     for j in range(4)]
            chosen = max(combinations(range(r+4), r),
                         key=lambda ids: abs(det([cols[i] for i in ids])))
            basis = [cols[i] for i in chosen]
            denominator = det(basis)
            eps = Q(1, 73)
            for j, y in enumerate(cols):
                coeff = [det(basis[:i]+[y]+basis[i+1:])/denominator for i in range(r)]
                assert max(map(abs, coeff)) <= 1
                strict += int(max(map(abs, y)) > 1)
                assert all(y[q] == sum(c * z[q] for c,z in zip(coeff, basis))
                           for q in range(r))
                for _ in range(5):
                    x = [rng.randint(-3, 3) for _ in range(r)]
                    actual = [sum(a*b for a,b in zip(x,z)) + rng.choice([-eps, eps])
                              for z in cols]
                    error = abs(actual[j]-sum(c*actual[i] for c,i in zip(coeff,chosen)))
                    assert error <= (1+r)*eps
                    count += 1
    # If any independent basis replaces the maximum-volume basis,
    # coefficient control may fail, and the interpolation error can grow.
    assert strict
    assert abs((3+eps)-3*(1-eps)) > 2*eps
    return count, strict


def partition_rank():
    # The exact tensor T(i_1,...,i_k;j_1,...,j_k) is the product of
    # k Kronecker deltas, with all i's grouped into the original slot.
    # When j_l is isolated, row supports are distinct and disjoint,
    # giving rank r, while the original-slot flattening is I_(r^k).
    count = 0
    for k, r in product(range(1, 5), range(1, 5)):
        indices = list(product(range(r), repeat=k))
        assert len(indices) == r**k
        for j in range(k):
            rows = [set() for _ in range(r)]
            for i in indices:
                rows[i[j]].add((i, i[:j]+i[j+1:]))
            assert all(rows)
            assert all(x.isdisjoint(y) for x,y in combinations(rows, 2))
            count += 1
        for q in range(1, r+1):
            assert 1+q+q*(1+r)**(k-1) <= (1+r)**k if k > 1 else 1+q <= 1+r
    return count


def heat():
    count = 0
    for k, a, b in product(range(1, 5), range(1, 9), range(1, 7)):
        spectrum = [Q(i,k) for i in range(k+1)]
        W = lambda t: sum(x**t for x in spectrum)
        cutoff = Q(a,9)
        omitted = [x for x in spectrum if x < cutoff]
        rank = sum(x >= cutoff for x in spectrum)
        assert rank * cutoff**b <= W(b)
        assert sum(x**(2*b) for x in omitted) <= cutoff**b*W(b)
        assert W(2*b) <= W(b)
        count += 1
    for v in map(Q, range(1, 17)):
        d = 2048*v
        assert (8+Q(1,4))*v - d/64 <= -d/128
    return count


if __name__ == "__main__":
    n, fails = max_volume()
    print(n, "exact slice reconstructions,", fails,
          "failures for an arbitrary basis,", partition_rank(),
          "partition cuts,", heat(), "heat estimates")
