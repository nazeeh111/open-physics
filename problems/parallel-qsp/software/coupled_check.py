#!/usr/bin/env python3
"""Independent checks for mixtures of two-bin words and serial responses."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, lcm

from basis_check import all_words, frequencies, packing, square
from verify import convolution, integer, require


@lru_cache(maxsize=256)
def order(n):
    """Ordinary coefficient vector of the serial response T_n."""
    if n < 2:
        return ((1,), (0,1))[n]
    r = [0]+[2*v for v in order(n-1)]
    for i,v in enumerate(order(n-2)):
        r[i] -= v
    return tuple(r)


def cost(d, scale):
    return isqrt((1+d)*scale*scale) if scale > 1 else 1


def rational(x):
    require(type(x) in (int,str),"integer or rational string required")
    return Q(x)


def check(poly, height, weighted, witness):
    """Bound the exact optimum and a relaxation with all bounded serial responses."""
    scale = 2**24 if weighted else 1
    require(witness["weighted"] is weighted and integer(witness["depth"],1) == height,
            "wrong mixture price")
    n = 2*height
    require(poly and len(poly) <= 2*n+1 and not any(poly[1::2]), "wrong mixed response")
    goal = [Q(0)] + list(map(Q,poly)) + [Q(0)]*(2*n+1-len(poly))
    total = [Q(0)]*len(goal)
    dual = list(map(rational,witness["dual"]))
    require(len(dual)==n+1,"dual shape")
    den = lcm(*(u.denominator for u in dual))
    count = all_words(2, height, tuple(int(v*den) for v in dual), den, scale)
    # 2 x T_2j = T_(2j+1) + T_(2j-1), with first dual value on x.
    serial = {1:dual[0]}
    for d in range(3,height+1,2):
        serial[d] = dual[d//2]-serial[d-2]
    require(all(abs(v)<=cost(d,scale) for d,v in serial.items()),"serial dual")
    lo = hi = mass = Q(0)
    copies = queries = Q(0)
    support = set()
    for kind, letters, c in witness["support"]:
        a = rational(c)
        require(type(letters) is list and a != 0,"empty coefficient")
        w = tuple(integer(j,1) for j in letters)
        require(tuple(sorted(w))==w and (kind,w) not in support,"word order or duplicate")
        support.add((kind,w))
        if kind=="serial":
            require(len(w)==1 and w[0] in serial,"order exceeds cap or has wrong parity")
            d = w[0]
            dot, coeff = serial[d], order(d)
            copy_count, query_count = 1,d
        else:
            require(kind=="parallel" and sum(w)<=n,"unsupported word")
            d = packing(w,2)
            require(d<=height,"packing")
            coeff = [0,1]
            for j in w:
                coeff = convolution(coeff, square(j))
            dot = sum(v*b for v,b in zip(dual,frequencies(w)))/4**len(w)
            copy_count, query_count = 2,sum(w)
        for i,v in enumerate(coeff):
            total[i] += a*v
        require(a*dot==abs(a)*cost(d,scale),"wrong signed price")
        lo += a*dot/scale
        if weighted:
            upper = isqrt((1+d)*2**80)
            upper += int(upper**2 < (1+d)*2**80)
            hi += abs(a)*Q(upper,2**40)
        else:
            hi += abs(a)
        mass += abs(a)
        copies += abs(a)*copy_count
        queries += abs(a)*query_count
    require(goal == total and 0<lo<=hi,"primal identity")
    # Prove an additional lower bound for arbitrary serial contractions
    # charged at degree. Taking the odd part preserves contraction.
    dilation = Q(1)
    require(set(witness["interpolation"]) == set(map(str,serial)),"missing degree")
    for d in serial:
        coeff = []
        for u,c in witness["interpolation"][str(d)]:
            x,b = rational(u),rational(c)
            require(0<x<=1,"interpolation outside the interval")
            coeff.append((x,b))
        for j in range(1,d+1,2):
            require(sum(b*sum(v*x**i for i,v in enumerate(order(j)))
                        for x,b in coeff)==serial[j],"wrong serial moments")
        dilation = max(dilation, sum(abs(b) for _,b in coeff)/cost(d,scale))
    exponent = 2 if weighted else 1
    return dict(bounds=(lo**exponent,hi**exponent), full_lower=(lo/dilation)**exponent,
                words=count, orders=len(serial), copies=copies/mass,queries=queries/mass)
