"""Exact finite controls for nested interface information."""
from fractions import Fraction as Q
from itertools import product


def distance(d, seed_step):
    # Number of active sites needed along a walk to cross a slab,
    # accounting for one coarse-link displacement at the cut.
    return (d//2 - 2*seed_step + seed_step-1)//seed_step


def path_test(n, alpha):
    # Site seeds are independent bits. Each observed bond is a noisy XOR.
    # If the hidden-seed component is not cut, observation of all bonds
    # creates long-range dependence. Pinning the central seed restores it.
    labels = list(product(range(2), repeat=n-1))
    center = n//2
    fails = trials = 0
    for obs in labels:
        joint = {(i,j,k): Q(0) for i,j,k in product(range(2), repeat=3)}
        for word in product(range(2), repeat=n):
            weight = Q(1, 2**n)
            for i,b in enumerate(obs):
                weight *= 1-alpha if word[i]^word[i+1] == b else alpha
            joint[word[0],word[-1],word[center]] += weight
        for k in (0,1):
            assert joint[0,0,k]*joint[1,1,k] == joint[1,0,k]*joint[0,1,k]
            trials += 1
        marg = {(i,j): joint[i,j,0]+joint[i,j,1] for i,j in product(range(2), repeat=2)}
        fails += int(marg[0,0]*marg[1,1] != marg[1,0]*marg[0,1])
    return trials, fails


if __name__ == '__main__':
    trials = fails = geometry = 0
    for n in (3,4,5,6):
        for den in (3,5,9):
            count, wrong = path_test(n,Q(1,den))
            trials += count
            fails += wrong
    assert 2*fails == trials
    for b in (4,5,8,12,21,40):
        for seed_step in range(1,b+1):
            assert distance(b**32, seed_step) > b**6
            assert 2*seed_step < b**6
            geometry += 1
    print(f'{trials} conditional factorizations, {fails} failures without separator seed')
    print(f'{geometry} spacing and central-corridor checks')
