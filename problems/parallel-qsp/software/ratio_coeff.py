"""Check the two factor identities using independent coefficient multiplication."""
from argparse import ArgumentParser
from fractions import Fraction
from math import lcm
from pathlib import Path

from ratio_check import read, require, rows, verify


def multiply(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                out[i+j] += u*v
    return out


def monic(sites, counts):
    stack = []
    for (a,h,_), k in zip(sites, counts, strict=True):
        # Clear denominators. Store the scaled leading coefficient so
        # that multiplication preserves exactly the intended monic form.
        u = a*a+h
        v = -2*a
        d = lcm(u.denominator, v.denominator)
        q = [int(d*u), int(d*v), d]
        stack.extend([q]*k)
    if not stack:
        return [1]
    while len(stack) > 1:
        if len(stack) % 2:
            stack.append([1])
        stack = [multiply(a,b) for a,b in zip(stack[::2], stack[1::2], strict=True)]
    return stack[0]


def replay(folder, m):
    name = f"pair-{m}"
    doc = read(folder/(name+".json"))
    proof = read(folder/(name+".proof.json"))
    info = verify(doc, proof)
    require(info["exact"], "expected exact")
    sites = rows(doc)
    counts = [k for _,_,k in sites]
    first = proof["take"]
    second = [n-i for n,i in zip(counts,first,strict=True)]
    u, v = monic(sites, first), monic(sites, second)
    w = monic(sites, counts)
    require(multiply(u,v) == w, "power-basis product")
    require(len(w) == 4*m+1 and len(u) == len(v) == 2*m+1, "degrees")
    require(all(z == 0 for z in w[1::2]) and min(w[::2]) > 0, "probability polynomial")
    # The normalized coefficient at x^(2j) is w[2j]/sum(w). These
    # probabilities give the unit-weight comparison on the same target.
    def peak(c):
        return max(sum(c),sum(c[::2])-sum(c[1::2]))
    k2 = Fraction(peak(u)*peak(v), peak(w))
    require(k2==info["upper_squared"] and peak(w)==sum(w), "endpoint cost")
    return len(w)


if __name__ == "__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    args=parser.parse_args()
    for m in (7,15,31,63):
        print(m, replay(args.folder,m), "coefficients match", flush=True)
