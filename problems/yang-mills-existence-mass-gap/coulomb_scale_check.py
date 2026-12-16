"""Exact score-scale checks for four-dimensional compact probes."""
from fractions import Fraction as Q
from itertools import product
from random import Random


def scales():
    b, r, S = Q(1, 2), Q(420, 1000), Q(498, 1000)
    m = b+r/2
    left = (2*m+r, 2*b-r+m+S, 4*b, 1-r+b+m, 1+2*b, 1+b+r)
    target = b+3*r
    assert min(left) > target
    assert S < 3*r/2 and 2*b+S > 7*r/2 and S < b
    # After multiplying the three forcing terms by l^2 and dividing by b.
    for j in range(421):
        l = Q(j, 1000)
        powers = (3*r/2-l/2, b-r/2+l/2, 2*b-3*l/2)
        assert min(powers) >= Q(29, 100)
    return min(left)-target


def permute(x, i, n, sign=1):
    y = list(x)
    y[i] = (x[i]+sign) % n
    return tuple(y)


def gradient(seed, n):
    rng = Random(seed)
    sites = list(product(range(n), repeat=4))
    axes = range(4)
    h = {x: rng.randrange(-7, 8) for x in sites}
    v = {(x, i): rng.randrange(-4, 5) for x in sites for i in axes}
    div = {x: sum(v[x, i]-v[permute(x, i, n, -1), i] for i in axes) for x in sites}
    cost = [0, 0]
    for x in sites:
        for i in axes:
            y = permute(x, i, n)
            lap = sum(2*v[x, i]-v[permute(x, j, n), i]-v[permute(x, j, n, -1), i]
                      for j in axes)
            score = lap-div[x]+div[y]
            term = (h[x]-h[y])*score
            cost[0] += term
            cost[1] += term*(1 if x[-1] < n//2 else -1)
    assert cost[0] == 0
    return bool(cost[1])


def row(n, rng):
    weights = [rng.randrange(-9, 10) for _ in range(n)]
    a = [rng.randrange(-7, 8) for _ in range(n)]
    value = weights[0]*sum(a)
    t = n
    while t > 1:
        for i in range(0, n, t):
            mid = i+t//2
            value += (weights[mid]-weights[i])*sum(a[mid:i+t])
        t //= 2
    assert value == sum(x*y for x, y in zip(weights, a))


if __name__ == "__main__":
    bad = sum(gradient(j, n) for n in (2, 3, 4, 5) for j in range(5))
    assert bad >= 18
    rng = Random(342915)
    for m in range(1, 10):
        for _ in range(20):
            row(2**m, rng)
    print(f"refined margin {scales()}, 421 temporal powers, 180 rows, "
          f"20 exact cancellations, {bad} failed partitioned gradients")
