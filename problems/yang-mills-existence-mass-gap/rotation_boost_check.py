"""Exact checks for opposite boosts and the dimensionless recurrence in rotation-gap."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product

indices = range(4)
sigma = (1, -1, -1, -1)
parameters = [(3,4,5), (5,12,13), (8,15,17)]
ch, sh = Q(5,4), Q(3,4)


def columns(i, sign):
    return [[ch if x == y and x in (0, i)
             else sign*sh if {x,y} == {0,i}
             else Q(int(x == y)) for x in indices] for y in indices]


def test():
    count = 0
    assert ch - sh == Q(1,2)
    assert ch + sh == 2
    for i in range(1,4):
        for sign in (-1,1):
            boost = columns(i,sign)
            for a,b in product(indices,repeat=2):
                assert sum(sigma[k]*boost[a][k]*boost[b][k] for k in indices) == sigma[a]*(a==b)
        for mu,nu in combinations_with_replacement(indices,2):
            def tensor(u,v):
                return u[mu]*v[nu] + (mu!=nu)*u[nu]*v[mu]
            for j in range(1,4):
                first, second = columns(i,1), columns(i,-1)
                difference = tensor(first[0],first[j])-tensor(second[0],second[j])
                if i == j:
                    expected = 2*ch*sh*((mu,nu) in ((0,0),(i,i)))
                else:
                    expected = 2*sh*({mu,nu} == {i,j})
                assert difference == expected
                count += 1
    assert 1/sh == Q(4,3) and 1/(ch*sh) == Q(16,15)
    for a,b,c in parameters:
        u = Q(a,c), Q(b,c)
        v = -u[1], u[0]
        assert u[0]*v[0]-u[1]*v[1] == -2*u[1]*v[1]
        assert u[0]*v[0]+u[1]*v[1] == 0
        assert u[1]*v[1] != 0
    assert 2*Q(22,7)**2 * Q(2,3)**4 < 4
    assert 4*32**8 == 2**42
    assert Q(2**42 * 6 * 2**4,2**49) == Q(3,4)
    assert Q(2**42 * 6 * 2**4,2**48) > 1
    print(count, "opposite-boost identities and", len(parameters), "Wick controls passed")
    print("One-step constant 3/4 verified, doubled threshold rejected")


if __name__ == "__main__":
    test()
