"""Exact inputs for a filter centered at x=3/4 and its reflection."""
from fractions import Fraction as Q
from argparse import ArgumentParser
from pathlib import Path
import json

CENTER = Q(3,4)
SIZES = (7,15,31,63,127,255,511)


def root_floor(x,degree):
    a,b = 0,1
    while b**degree <= x:
        b *= 2
    while a+1 < b:
        c = (a+b)//2
        if c**degree <= x:
            a = c
        else:
            b = c
    return a


def geometry(m, shift=False):
    if type(m) is not int or m < 7 or m%2 != 1:
        raise ValueError("m must be odd and at least seven")
    N = 10**6*m*m
    p1 = root_floor(4*N**5,5)
    p3 = root_floor(4**3*N**5,5)
    heavy = m//6
    chosen = (m+1)//2-heavy
    u = []
    for i in range(1,m+1):
        sign = 1 if i <= chosen else -1
        r = Q((p3 if i <= heavy else p1)-sign*(i+1),N)
        if shift and i==chosen+1:
            r = Q(p1,N)
        u.append((r-1)/(r+1))
    return u


def input_for(m, shift=False):
    a = CENTER
    types = [[str(z*3*a),0,4*m] for z in (-1,1)]
    for t in geometry(m,shift):
        types.extend([[str(z*a*t),str(a*a*(1-t*t)),1] for z in (-1,1)])
    return {"k":2, "types":types}


def encode(doc):
    return (json.dumps(doc,separators=(",",":"))+"\n").encode("ascii")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m",type=int)
    parser.add_argument("output",type=Path)
    parser.add_argument("--shift",action="store_true")
    options = parser.parse_args()
    data = encode(input_for(options.m,options.shift))
    with options.output.open("xb") as target:
        target.write(data)
