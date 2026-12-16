"""Exact paired-endpoint and collar checks on a binary transfer path."""
from fractions import Fraction as Q
from itertools import product


def mul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)]
            for row in a]


def power(a, k):
    if k == 1:
        return a
    return mul(a, power(a,k-1))


def run(q, L, d):
    # Short or long complementary arc with or without fixed collar endpoints.
    B = [[1, q],[q, 1]]
    U = power(B,L)
    r = U[0][0]/U[0][1]
    short = power(B, d)
    assert short[0][0] == short[1][1] and short[0][1] == short[1][0]
    worst = Q(1)
    masks = 0
    if d > 2*L:
        mid = power(B,d-2*L)
    for x,y,u,v in product((0,1), repeat=4):
        if d > 2*L:
            assert sum(U[x][a]*mid[a][b]*U[b][y]
                       for a,b in product((0,1),repeat=2)) == short[x][y]
        for a,b in product((0,1), repeat=2):
            def weight(x,y):
                other = U[x][a]*U[b][y] if d > 2*L else short[x][y]
                return U[x][u]*U[y][v]*other
            ratio = weight(x,y)/weight(1-x,1-y)
            worst = max(worst,ratio)
            assert ratio <= r**4
            masks += int(ratio > r**2)
    assert worst == r**(4 if d > 2*L else 2)
    assert bool(masks) == (d > 2*L)
    return masks


def telescope(k):
    # Node differences recover a sum on adjacent pairs.
    points = list(product((-1,1), repeat=k+1))
    def f(x):
        return sum((j+1)*x[j]+x[j]*x[j+1] for j in range(k))
    def flip(x, i):
        return tuple(-v if t == i else v for t,v in enumerate(x))
    failures = 0
    for x in points:
        single = sum(f(flip(x,j))-f(x) for j in range(k+1))
        pair = sum(f(flip(flip(x,j),j+1))-f(flip(x,j))-f(flip(x,j+1))+f(x)
                   for j in range(k))
        net = f(tuple(-v for v in x))-f(x)
        assert single+pair == net
        failures += int(single != net)
    return len(points),failures


if __name__ == "__main__":
    cases = [run(Q(n,7),l,d) for n,l,d in product(range(1,7),range(1,4),range(1,10))]
    counts = [telescope(k) for k in range(1,6)]
    assert sum(cases)>0
    print(len(cases), "paired collar checks,",sum(cases), "violations of raw two-power bound")
    print(sum(x for x,y in counts), "telescopes,",sum(y for x,y in counts),
          "failures without mixed terms")
