#!/usr/bin/env python3
"""Exact checks for the finite repair obstruction in coarse-source-return.md.

One unit of angle represents 1/m² turns. On the chosen slice of the spatial
torus the background integer link field is supported in a rectangular block.
All bounds in the program are on the wrapped angles, before conversion to a
particular group's normalized chord. Other time slices are identical.
"""
from itertools import product


def audit(q):
    m = 8*q+1
    M = m*m
    D = 18*q
    lo, hi = -6*q, m+6*q
    xlo, xhi = lo, D//2

    def link(k, x, y, z):
        if not 1 <= x <= D:
            return 0
        if k == 1 and y == 0 and 0 < z < m:
            return m*(m-z)
        if k == 2 and 0 < y < m and 0 <= z < m:
            return y-m
        return 0

    def raw(k, x, y, z):
        def d(i, j):
            return link(j, x+(i==0), y+(i==1), z+(i==2))-link(j, x,y,z)
        i, j = (k+1)%3, (k+2)%3
        return d(i,j)-d(j,i)

    def centered(v):
        return (v+M//2)%M-M//2

    # Verify every possibly nonzero curl, including edges just outside.
    # A larger period just adds zero cells. All time plaquettes are identity.
    max_smooth = 0
    defects = {}
    curl = {}
    for x,y,z in product(range(-1, D+2), range(-1,m+1), range(-1,m+1)):
        for k in range(3):
            v = raw(k,x,y,z)
            if v:
                curl[k,x,y,z] = v
            if k == 0:
                inside = 1 <= x <= D and 0 <= y < m and 0 <= z < m
                assert v == int(inside)*(1-M*int(y==z==0))
            if k and v:
                assert x in (0,D) and 0 <= y < m and 0 <= z < m
            if x not in (0,D):
                max_smooth = max(max_smooth,abs(centered(v)))
    assert max_smooth == 1
    for (k,x,y,z), v in curl.items():
        for sign in (-1,1):
            p = x-int(sign==1 and k==0), y-int(sign==1 and k==1), z-int(sign==1 and k==2)
            a,b = defects.get(p,(0,0))
            defects[p] = (a+sign*v, b+sign*centered(v))
    assert all(a==0 and b%M==0 for a,b in defects.values())
    assert all(x in (0,D) for (x,_,_),(_,b) in defects.items() if b)
    assert sum(b for (x,_,_),(_,b) in defects.items() if x==0)==M
    assert sum(b for (x,_,_),(_,b) in defects.items() if x==D)==-M

    # Oriented flux on the six faces of the retained box.
    flux = canonical = 0
    sides = [(xlo,xhi), (lo,hi), (lo,hi)]
    for k in range(3):
        for sign in (-1,1):
            ranges = [range(a,b) for a,b in sides]
            ranges[k] = [sides[k][int(sign>0)]]
            for x,y,z in product(*ranges):
                v = sign*raw(k,x,y,z)
                assert abs(centered(v)) <= 1
                if v:
                    assert k==0 and sign==1 and x==xhi
                flux += v
                canonical += centered(v)
    assert flux == 0 and canonical == M
    assert 6*q > 2*q+1
    print("q",q,"m",m,"smooth units",max_smooth,
          "raw total", flux, "canonical turns",canonical//M)


if __name__=="__main__":
    for q in (1,2,3,4):
        audit(q)

