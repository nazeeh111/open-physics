#!/usr/bin/env python3
"""Finite checks for A dyadic gauge for thermal traces and Polyakov holonomies.

Uses only the standard library. The volume determinant checks are exact over
the rationals. Rotations, derivatives and twist factors use floating point.
"""
from fractions import Fraction as F
from itertools import product
from math import acos, asinh, cos, cosh, exp, log, pi, prod, sin, sqrt


def determinant(rows):
    """Sparse rational elimination with partial pivoting in the given order."""
    n = len(rows)
    a = [dict(row) for row in rows]
    result = F(1)
    for k in range(n):
        j = next((j for j in range(k,n) if a[j].get(k,0)), None)
        if j is None:
            return F(0)
        if j!=k:
            a[k],a[j] = a[j],a[k]
            result = -result
        pivot = a[k].pop(k)
        result *= pivot
        for j in range(k+1,n):
            if k not in a[j]:
                continue
            factor = a[j].pop(k)/pivot
            for col,value in a[k].items():
                z = a[j].get(col,F(0))-factor*value
                if z:
                    a[j][col] = z
                else:
                    a[j].pop(col,None)
    return result


def vertices_and_edges(grid):
    sites = list(product(*grid))
    edges = []
    for point in sites:
        for i,axis in enumerate(grid):
            k = axis.index(point[i])
            if k+1<len(axis):
                other = point[:i]+(axis[k+1],)+point[i+1:]
                edges.append((point,other))
    return sites,edges


def scaled(row,a):
    return {k:a*v for k,v in row.items() if v}


def gauge(sides):
    grid = tuple((0,n-1) for n in sides)
    sites,edges = vertices_and_edges(grid)
    free = 0
    fields = {}
    # Tree obtained by changing coordinates in increasing order.
    for edge in edges:
        x,y = edge
        i = next(i for i in range(3) if x[i]!=y[i])
        if all(v==0 for v in x[i+1:]):
            fields[edge] = {}
        else:
            fields[edge] = {free:F(1)}
            free += 1
    expected = 1
    stars = []
    plain = 0
    while any(len(axis)<n for axis,n in zip(grid,sides)):
        old = grid
        grid = tuple(tuple(sorted(set(axis)|{(a+b)//2 for a,b in zip(axis,axis[1:])}))
                     for axis in old)
        sites,edges = vertices_and_edges(grid)
        past,fields = fields,{}
        for (x,y),row in past.items():
            mid = tuple((i+j)//2 for i,j in zip(x,y))
            if mid==x:
                fields[x,y] = row
            else:
                fields[x,mid] = scaled(row,F(1,2))
                fields[mid,y] = scaled(row,F(1,2))
        def kind(x):
            return sum(v not in axis for v,axis in zip(x,old))
        for k in (2,3):
            for center in sites:
                if kind(center)!=k:
                    continue
                inbound = []
                for edge in edges:
                    x,y = edge
                    if x==center and kind(y)==k-1:
                        inbound.append((edge,-1))
                    if y==center and kind(x)==k-1:
                        inbound.append((edge,1))
                assert len(inbound)==2*k
                stars.append(2*k)
                expected *= 2*k
                last = {}
                for edge,sign in inbound[:-1]:
                    assert edge not in fields
                    fields[edge] = {free:F(sign)}
                    last[free] = F(-1)
                    free+=1
                edge,sign = inbound[-1]
                fields[edge] = scaled(last,sign)
                for j in last:
                    assert sum(sign*fields[edge].get(j,0) for edge,sign in inbound)==0
        for edge in edges:
            if edge not in fields:
                assert kind(edge[0])==kind(edge[1])>0
                fields[edge]={free:F(1)}
                free+=1
                plain+=1
        # The exact linear reconstruction must preserve every old segment.
        for (x,y),row in past.items():
            mid = tuple((i+j)//2 for i,j in zip(x,y))
            if mid==x:
                assert fields[x,y]==row
            else:
                assert fields[x,mid]==fields[mid,y]
                assert scaled(fields[x,mid],2)==row
    assert free==len(edges)-len(sites)+1
    ids = {x:free+i for i,x in enumerate(sites[1:])}
    matrix = []
    for edge in edges:
        x,y = edge
        row = fields[edge].copy()
        if x in ids:
            row[ids[x]] = F(1)
        if y in ids:
            row[ids[y]] = F(-1)
        matrix.append(row)
    actual = abs(determinant(matrix))
    assert actual==expected
    return len(edges), stars.count(4), stars.count(6), plain, int(actual)


def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))


def times(c,a):
    return tuple(c*x for x in a)


def norm(a):
    return sqrt(sum(x*x for x in a))


def mul(*matrices):
    a,*rest = matrices
    for b in rest:
        a = tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in zip(*b)) for row in a)
    return a


def inverse(a):
    return tuple(zip(*a))


def rotation(x):
    a,b,c=x
    v=((0,-c,b),(c,0,-a),(-b,a,0))
    v2=mul(v,v)
    theta=norm(x)
    s=sin(theta)/theta if theta else 1.
    t=(1-cos(theta))/theta**2 if theta else 0.5
    return tuple(tuple(float(i==j)+s*v[i][j]+t*v2[i][j] for j in range(3))
                 for i in range(3))


def angle(r):
    theta=acos(max(-1.,min(1.,(sum(r[i][i] for i in range(3))-1)/2)))
    factor=theta/(2*sin(theta)) if theta>1e-10 else 0.5
    return times(factor,(r[2][1]-r[1][2],r[0][2]-r[2][0],r[1][0]-r[0][1]))


def rotations():
    for q in (2,4,6):
        logs=[(0.03*cos(k),0.04*sin(k),0.02*(-1)**k) for k in range(q-1)]
        logs.append(tuple(-sum(col) for col in zip(*logs)))
        target=rotation((0.7,-0.1,0.2))
        values=[mul(rotation(v),target) for v in logs]
        estimate=values[0]
        for _ in range(12):
            displacements=[angle(mul(w,inverse(estimate))) for w in values]
            delta=tuple(sum(col)/q for col in zip(*displacements))
            estimate=mul(rotation(delta),estimate)
        assert norm(angle(mul(estimate,inverse(target))))<1e-12
        assert max(norm(plus(x,times(-1.,y))) for x,y in zip(displacements,logs))<1e-12
    previous=None
    for k in range(3,9):
        t=2**(-k)
        a=(t,0,0)
        b=(0,t,0)
        diff=plus(a,times(-1,b))
        v=mul(rotation(a),rotation(times(-1.,b)))
        err=[]
        for fraction in (0.,-0.5,0.5):
            r=rotation(times(fraction,a))
            err.append(norm(plus(angle(mul(r,v,inverse(r))),times(-1.,diff))))
        if previous:
            ratios=[x/y for x,y in zip(previous,err)]
            assert all(3.9<x<4.1 for x in (ratios[0],ratios[2]))
            assert 7.8<ratios[1]<8.2
        previous=err
    return ratios


def twist():
    cases=0
    for r,xi,t in product((2,3,5,7),(0.001,0.1,0.75),(pi/6,pi/3,pi)):
        w=2*asinh(sqrt(xi)/2)
        exact=2*(cosh(r*w)-cos(t))
        finite=prod(xi+4*sin((2*pi*j+t)/(2*r))**2 for j in range(r))
        assert abs(exact-finite)<1e-11*(1+exact)
        # Compare the trace loss for a conjugate pair of phases with the
        # j=1 term of the positive logarithmic expansion.
        loss=log(exact/(2*(cosh(r*w)-1)))
        assert loss+1e-12 >= 2*(1-cos(t))*exp(-r*w)
        cases+=1
    return cases


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("These checks require Python assertions.")
    for lengths in ((2,2,2),(3,3,3),(3,4,2),(3,3,4),(4,4,4),(5,4,3)):
        print("Box, edges, four-stars, six-stars, unsplit extras, Jacobian",
              lengths,gauge(lengths))
    print("Half-angle doubling ratios, uncorrected, corrected and wrong sign",rotations())
    print("Gaussian twists",twist())
