"""Finite order checks of twisted flat shifts, stabilizers and momentum addition."""
from collections import Counter
from itertools import product, permutations
from math import asinh, sin, sqrt, pi


def trace_counts(N):
    # Commuting pi rotations in SO(3) form a nontoral flat triple.
    twists = ((0,1,1),(1,0,1),(1,1,0))
    D = Counter({(0,0,0):1})
    strict = 0
    for n in range(1,2*N+2):
        A = Counter()
        for v,w in D.items():
            for i,s in product(range(3),(-1,1)):
                A[tuple(x+s*(j==i) for j,x in enumerate(v))] += w
        D = A
        scalar = twisted = 0
        for v,w in D.items():
            if any(x%N for x in v):
                continue
            scalar += 3*w
            twisted += w*sum((-1)**sum(a*(b//N) for a,b in zip(e,v)) for e in twists)
        assert scalar >= twisted
        assert n != N or scalar > twisted
        assert n >= N or scalar == twisted
        strict += scalar > twisted
    return strict


def momentum(N):
    count = naive = 0
    # Frequencies on a twisted one-axis ring are half integers when holonomy is -1.
    w = lambda v:2*asinh(sqrt(sum(sin(pi*x/(2*N))**2 for x in v)))
    for a in product(range(2*N),repeat=2):
        if not any(a):
            continue
        for shifts in product(range(N),repeat=2):
            b = tuple((x+2*i)%(2*N) for x,i in zip(a,shifts))
            if not any(b):
                continue
            p = tuple((x+y)%(2*N) for x,y in zip(a,b))
            assert not any(x%2 for x in p)
            assert w(p) < w(a)+w(b)
            count += 1
            naive += any(x%2 for x in a)
    return count,naive


def compose(a,b):
    return tuple(a[i] for i in b)


def inverse(a):
    return tuple(a.index(i) for i in range(3))


def stabilizers():
    # A disconnected compact toy stabilizer. Haar in the gauge variable
    # pushes to uniform orbit mass, with a full residual fiber at each point.
    G = list(permutations(range(3)))
    count = 0
    for a in G:
        arr = Counter(compose(compose(g,a),inverse(g)) for g in G)
        H = [g for g in G if compose(g,a)==compose(a,g)]
        assert len(arr)*len(H)==len(G)
        assert all(w == len(H) for w in arr.values())
        count += len(arr)
    return count


if __name__ == "__main__":
    print("strict full-trace suppressions:", sum(trace_counts(N) for N in (3,4,5,6)))
    checks = [momentum(N) for N in (3,4,5,6)]
    print("two-mode sums, false untwisted inputs:", *(sum(t) for t in zip(*checks)))
    print("uniform orbit fibers:", stabilizers())
