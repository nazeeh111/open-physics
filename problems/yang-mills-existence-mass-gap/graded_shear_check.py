#!/usr/bin/env python3
"""Exact checks for Shear spectral asymptotics and scalar pairs.

For one colour suppress pi^(-2) per curvature covariance. Tested finite
rational identities and scales supplement the unbounded analytic arguments.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import factorial


axes = range(4)
pairs = tuple(combinations(axes, 2))


def inversion(x):
    norm = sum(y*y for y in x)
    return [[int(i == j) - Q(2*x[i]*x[j], norm) for j in axes] for i in axes]


def minor(a, i, j, k, l):
    return a[i][k]*a[j][l] - a[i][l]*a[j][k]


def sign_projection():
    surviving = []
    for p, q in combinations_with_replacement(pairs, 2):
        odd = tuple(i for i in axes if (p+q).count(i) % 2)
        if odd == (1,2):
            surviving.append((p,q))
        for d in axes:
            assert tuple(i for i in axes if (p+q+(d,)).count(i) % 2) != (1,2)
    assert surviving == [((0,1),(0,2)), ((1,3),(2,3))]
    swap = (3,1,2,0)
    def rotate(p):
        return tuple(sorted(swap[i] for i in p))
    assert tuple(rotate(p) for p in surviving[0]) == surviving[1]
    # Both factors acquire a minus sign under reordering.
    assert all(swap[a] > swap[b] for a,b in surviving[0])
    Ip = inversion((0,1,1,0))
    Im = inversion((0,1,-1,0))
    for p, q in combinations_with_replacement(pairs, 2):
        n = (1 if p == q else 2)*(minor(Ip,*p,*q) - minor(Im,*p,*q))
        assert n == (-4 if (p,q) in surviving else 0)
    print("21 curvature pairs, 84 first derivatives and 21 Wick coefficients checked")


def tensor_test():
    count = 0
    for z in product((-1,0,1,2), repeat=4):
        if not any(z):
            continue
        inv = inversion(z)
        y = sum(minor(inv,*p,*q)**2 for p,q in product(pairs, repeat=2))
        assert y == 6
        raw = sum(minor(inv,1,j,1,k)*minor(inv,2,j,2,k)
                  + minor(inv,1,j,2,k)*minor(inv,2,j,1,k)
                  for j,k in product((0,3), repeat=2))
        u = sum(v*v for v in z)
        a, b = Q(z[1]**2,u), Q(z[2]**2,u)
        assert raw == 2*(1 - 2*(a+b) + 8*a*b)
        count += 1
    print(f"{count} separated directions with exact shear and scalar contractions")


def normalization_test():
    # Ratios of the spatial beta integrals after removing pi^2.
    radii = [Q(1,8)]
    for j in range(2):
        radii.append(radii[-1]*Q(3+2*j, 8+2*j))
    assert radii == [Q(1,8),Q(3,64),Q(3,128)]
    shear = 2*(radii[0] - Q(4,3)*radii[1] + Q(8,15)*radii[2])
    assert shear == Q(3,20)
    mass_coefficient = 4*shear/factorial(4)
    cumulative = mass_coefficient/6
    assert cumulative == Q(1,240)
    assert Q(1,48)/cumulative == 5
    # q^j sqrt(1-q) on [0,1].
    beta = [Q(2,3)]
    for j in range(1,4):
        beta.append(beta[-1]*Q(2*j,2*j+3))
    integral = 4*beta[1]+2*beta[2]-beta[3]
    assert integral == Q(80,63)
    assert factorial(9)*mass_coefficient*integral/8 == 1440
    print("Spatial integral, spectral mass coefficient and curl coefficient checked")


@lru_cache(None)
def kernel(z):
    M = inversion(z)
    d4 = sum(x*x for x in z)**2
    return tuple(tuple(minor(M,*p,*q)/d4 for q in pairs) for p in pairs)


def mul(a,b):
    return tuple(tuple(sum(i*j for i,j in zip(row,col) if i and j)
                       for col in zip(*b)) for row in a)


def loop(mats, cycle):
    result = mats[cycle[-1],cycle[0]]
    for i,j in zip(cycle,cycle[1:]):
        result = mul(result,mats[i,j])
    return sum(row[i] for i,row in enumerate(result))


def four(points):
    mats = {(i,j):kernel(tuple(x-y for x,y in zip(points[i],points[j])))
            for i in axes for j in axes if i != j}
    disconnected = sum(loop(mats,(0,i))*loop(mats,tuple(j for j in (1,2,3) if j != i))
                       for i in (1,2,3))/4
    connected = sum(loop(mats,c) for c in ((0,1,2,3),(0,1,3,2),(0,2,1,3)))
    return disconnected + connected


def four_point_test():
    values = []
    for j in range(3,11):
        t = Q(1,2**j)
        def coords(d,which):
            return ((d,t,which*t,0),(d,-t,-which*t,0))
        g = sum(a*b*four(coords(-1,a)+coords(1,b)) for a,b in product((1,-1),repeat=2))
        ratio = (8*t*t)**4*(2**8)*g
        values.append(ratio)
    assert all(x > 0 for x in values)
    assert abs(values[-1]-32) < Q(1,1000)
    print("8 finite Gram contractions with all Wick cycles and pairings checked")
    print("Last normalized four-point value (t=1/1024) is within 1/1000 of 32")


if __name__ == "__main__":
    sign_projection()
    tensor_test()
    normalization_test()
    four_point_test()

