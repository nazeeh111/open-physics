"""Reproduce the seven-vertex count without the C++ enumerator.

Build graphs one vertex at a time. Use color refinement to limit the number of
permutations. Count each final labelled orbit by its automorphism group.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial


def check(b, message):
    if not b:
        raise ArithmeticError(message)


def colors(G):
    nodes = range(len(G))
    adj = [[j for j in nodes if r & (1 << j)] for r in G]
    tag = [len(v) for v in adj]
    for _ in range(3):
        labels = [(tag[i], tuple(sorted(tag[j] for j in adj[i]))) for i in nodes]
        dense = {t: i for i, t in enumerate(sorted(set(labels)))}
        tag = [dense[t] for t in labels]
    groups = defaultdict(list)
    for j, t in enumerate(tag):
        groups[t].append(j)
    return tuple(tuple(groups[t]) for t in sorted(groups))


@lru_cache(maxsize=8192)
def orders(classes):
    return [sum(t, ()) for t in product(*(permutations(v) for v in classes))]


def canonical(G):
    best = None
    aut = 0
    adj = [[i for i in range(len(G)) if a >> i & 1] for a in G]
    for order in orders(colors(G)):
        inverse = [0]*len(G)
        for s, i in enumerate(order):
            inverse[i] = 1 << s
        result = tuple(sum(inverse[a] for a in adj[j]) for j in order)
        if best is None or result < best:
            best, aut = result, 1
        elif best == result:
            aut += 1
    return best, aut


def classes():
    graphs = {(): 1}
    for i in range(7):
        new = {}
        for G in graphs:
            for end in range(1 << i):
                T = tuple(row+((end >> j & 1) << i) for j, row in enumerate(G))+(end,)
                key, count = canonical(T)
                new[key] = count
        graphs = new
        n = i+1
        check(all(factorial(n) % a == 0 for a in graphs.values()), n)
        check(sum(factorial(n)//a for a in graphs.values()) == 1 << (n*i//2), n)
        print(n, 'vertices', len(graphs), 'classes', flush=True)
    return graphs


# Use all masks, independent of the single-site construction in the direct check.
ERRORS = [(a, b) for a in range(128) for b in range(128) if 1 <= (a | b).bit_count() <= 2]


def dimension(G):
    check(len(ERRORS) == 210, 'Pauli list')
    images = {a: sum(((x & a).bit_count() % 2) << i for i, x in enumerate(G))
              for a in {a for a, b in ERRORS}}
    diagonal = {a for a, b in ERRORS if images[a] == b}
    missing = set(range(1, 128))-{images[a] ^ b for a, b in ERRORS}
    triples = [(x, y) for x, y in combinations(sorted(missing), 2)
               if (x ^ y) > y and (x ^ y) in missing]
    if not triples:
        return 0
    # A character separates a triple if it is nonconstant on the triple and zero label.
    fails = {a: {j for j, (x, y) in enumerate(triples)
                 if ((a & x).bit_count() | (a & y).bit_count()) % 2 == 0}
             for a in diagonal}
    if any(not s for s in fails.values()):
        return 1
    if any(a ^ b in diagonal and fails[a].isdisjoint(fails[b])
           for a, b in combinations(diagonal, 2)):
        return 2
    return 3


def count():
    totals, orbits = Counter(), Counter()
    for G, aut in classes().items():
        status = dimension(G)
        check((status == 3) == (sum(x.bit_count() for x in G) <= 2), G)
        totals[status] += factorial(7)//aut
        orbits[status] += 1
    print('Classes. Dimensions 0, 1, 2, exceptions', tuple(orbits[i] for i in range(4)))
    return tuple(totals[i] for i in range(4))


if __name__ == '__main__':
    print('Labelled graphs. Dimensions 0, 1, 2, exceptions', count())
