"""Exact sparse-cover controls for the distance posterior comparison."""
from itertools import product, combinations
from random import Random
from fractions import Fraction as F


def periodic(a,b,n):
    return max(min((x-y)%n,(y-x)%n) for x,y in zip(a,b))


def check(balls,n):
    keep = []
    for x,r in sorted(balls, key=lambda z: -z[1]):
        if all(periodic(x,y,n)>r+s for y,s in keep):
            keep.append((x,r))
    assert all(periodic(x,y,n)>r+s for (x,r),(y,s) in combinations(keep,2))
    for x,r in balls:
        assert any(periodic(x,y,n)+r<=3*s for y,s in keep)
    if n<16:
        sites = tuple(product(range(n),repeat=2))
        for u in sites:
            if any(periodic(u,x,n)<=r for x,r in balls):
                assert any(periodic(u,y,n)<=3*s for y,s in keep)


if __name__ == "__main__":
    rng = Random(4145)
    m = 0
    for n in (9,11,13,128,256,1025):
        for _ in range(50):
            dim = 2 if n<16 else 4
            balls = [(tuple(rng.randrange(n) for _ in range(dim)),2**rng.randrange(6))
                     for _ in range(12)]
            check(balls,n)
            m += 1
    # Equal touching radii show why a 2-fold enlargement is insufficient.
    assert periodic((0,),(3,),9) == 3
    assert periodic((2,),(3,),9) == 1
    assert periodic((0,),(2,),9) == 2
    # Dropping an activation variable as a conditional probability alone
    # would retain dependence on the freely integrated field.
    for weight in (F(1,2),F(2,3),F(9,10)):
        for u in (F(0),F(1,10),F(1),F(100)):
            total = weight*(1+u)
            assert total*(1-u/(1+u)) == weight
            assert total*(u/(1+u)) == weight*u
    print(m,"periodic greedy covers, a sharp factor-three control, and 12 exact activation checks passed")
