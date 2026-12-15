"""Exact binary Pauli replay of the star examples. Python 3, standard library.

An operator's two masks record its X and Z components (Y has both).
All test predicates ignore overall phase. Involution signs for the common
eigenvector follow from using T tensor conjugate(T) in the manuscript.
"""
from itertools import combinations


def require(test, why):
    if not test:
        raise AssertionError(why)


def support(a):
    return a[0] | a[1]


def odd(a, b):
    return ((a[0] & b[1]).bit_count() + (a[1] & b[0]).bit_count()) % 2


def times(a, b):
    return a[0] ^ b[0], a[1] ^ b[1]


def gamma(j):
    return 1 << j, (1 << j)-1


def check_stars(m):
    n = m*(m-1)//2
    edges = list(combinations(range(m), 2))
    index = {e: i for i, e in enumerate(edges)}
    stars = [(0, 0)]*m
    for j, (a, b) in enumerate(edges):
        stars[a] = times(stars[a], (1 << j, 0))
        stars[b] = times(stars[b], (0, 1 << j))
    require(all(support(w).bit_count() == m-1 for w in stars), 'star size')
    require(sum(support(w).bit_count() for w in stars) == 2*n, 'incidence')
    for a, b in edges:
        require(support(stars[a]) & support(stars[b]) == 1 << index[a, b],
                'unique intersection')
        require(odd(stars[a], stars[b]), 'star anticommutation')
    # A cycle chooses the other endpoint's Pauli, also for odd m.
    ds = []
    for a in range(m):
        b = (a+1) % m
        e = tuple(sorted((a, b)))
        j = index[e]
        d = (0, 1 << j) if a < b else (1 << j, 0)
        require(support(d).bit_count() == 1, 'effective locality')
        require([i for i, w in enumerate(stars) if odd(w, d)] == [a],
                'exactly one star')
        ds.append(d)
    require(len(set(map(support, ds))) == m, 'distinct cycle edges')
    ts = [times(p, d) for p, d in zip(stars, ds)]
    for a, b in edges:
        require(odd(ts[a], ts[b]), 'T anticommutation')
        require(not odd(ds[a], ds[b]), 'commuting cycle Paulis')
    # Original perfect matching, whose charge at a matched edge uses Y.
    if m % 2 == 0:
        qs = []
        for r in range(m//2):
            pair = (2*r, 2*r+1)
            spin = 1 << index[pair]
            g = gamma(r)
            q = spin | (g[0] << n), spin | (g[1] << n)
            require(tuple(i for i, w in enumerate(stars) if odd(q, w)) == pair,
                    'matching incidence')
            qs.append(q)
        for r, s in combinations(range(m//2), 2):
            require(odd(qs[r], qs[s]), 'matching charge anticommutation')
            for a in (2*r, 2*r+1):
                for b in (2*s, 2*s+1):
                    require(not odd(times(qs[r], stars[a]), times(qs[s], stars[b])),
                            'commuting pair blocks')
        for r in range(m//2):
            flip = times(stars[2*r], stars[2*r+1])
            for a, w in enumerate(stars):
                require(odd(flip, times(w, qs[a//2])) == (r == a//2),
                        'one sign flips')
    return n


if __name__ == '__main__':
    require(odd((1, 0), (0, 1)), 'one-site endpoint')
    for m in range(3, 66):
        count = check_stars(m)
    print(f'Exact star and cycle checks passed for 3 ≤ M ≤ 65, up to {count} battery sites.')
    print('The perfect-matching relations and individual sign flips passed for all even cases.')
