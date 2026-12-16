"""Finite algebra and countercontrols for surface-entropy.tex."""
from fractions import Fraction as Q
from itertools import product
from math import log
from random import Random


def entropy(d):
    return -sum(float(p)*log(float(p)) for p in d.values() if p)


def marginal(d, coords):
    out = {}
    for x, p in d.items():
        y = tuple(x[i] for i in coords)
        out[y] = out.get(y, 0) + p
    return out


def info(d, a, b, j):
    return (entropy(marginal(d, a+j)) + entropy(marginal(d, b+j))
            - entropy(marginal(d, j)) - entropy(marginal(d, a+b+j)))


def conditioning():
    rng = Random(129)
    for trial in range(160):
        law = {x: rng.randint(0, 17) for x in product((0,1), repeat=4)}
        total = sum(law.values())
        law = {x: Q(v, total) for x,v in law.items()}
        a,b,j,k = [(u,) for u in range(4)]
        diff = (info(law,a,k,j)+info(law,a,b,j+k)-info(law,a,b,j))
        assert diff >= -1e-12 and abs(diff-info(law,a,k,b+j)) < 1e-12
    # CMI need not be lower semicontinuous under weak convergence when
    # the last-draw weighting has no equicontinuity. Two independent 1/4
    # noise flips given the alternating parity of successively finer cells.
    for depth in range(2,9):
        n = 2**depth
        d = {(a,b,j): Q((3 if a==j%2 else 1)*(3 if b==j%2 else 1),16*n)
             for a,b,j in product((0,1),(0,1),range(n))}
        assert abs(info(d,(0,),(1,),(2,))) < 1e-11
        for scale in range(depth):
            m = 2**scale
            dc = {}
            for (a,b,j),p in d.items():
                key=(a,b,j*m//n)
                dc[key]=dc.get(key,0)+p
            assert info(dc,(0,),(1,),(2,)) > 0.03
    print("160 exact probability tables and 35 conditioning countercontrols passed")


def exchange():
    rng = Random(2466)
    bits = list(product((0,1), repeat=3))
    energy = {x:rng.randrange(-200,200) for x in bits}
    base = energy[0,0,0]

    def part(x, keep):
        return tuple(v if i in keep else 0 for i,v in enumerate(x))

    def err(x, partition):
        return energy[x]-base-sum(energy[part(x,c)]-base for c in partition)

    def swap(fields):
        x,*ys = map(list, fields)
        for i,y in enumerate(ys):
            x[i],y[i] = y[i],x[i]
        return [tuple(x)] + list(map(tuple,ys))

    tiles = [(i,) for i in range(3)]
    groups = [tiles]+[[(i,), tuple(j for j in range(3) if j!=i)] for i in range(3)]
    cases = 0
    for old in product(bits, repeat=4):
        new = swap(old)
        assert tuple(swap(new)) == old
        e = sum(energy[x]-energy[y] for x,y in zip(old,new))
        assert sum(err(x,p)-err(y,p) for x,y,p in zip(old,new,groups)) == e
        for i in range(3):
            assert part(old[i+1],groups[i+1][1]) == part(new[i+1],groups[i+1][1])
        cases += 1
    print(cases, "exact three-tile swaps and remote support controls passed")


if __name__ == "__main__":
    exchange()
    conditioning()
