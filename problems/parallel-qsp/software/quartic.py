#!/usr/bin/env python3
"""Optimize an even quartic in a Chebyshev signal from [m,A,B,C].

For t=T_m(x), use t-a-ib and t+a-ib in opposite mode, or
t+i*imag1 and t+i*imag2 in centered mode. Scale each by (A/N)^.25.
The proof returns brackets for algebraic parameters. The exact
values are the nonnegative radicals specified in the paper.
"""
import argparse
import json
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

from quartic_check import encode, need, parse, read, report_json, verify


def optimize(src, bits=48):
    m, A, B, C = parse(src)
    need(type(bits) is int and 1 <= bits <= 1024, "requested precision")
    N = max(C, A+B+C)
    doc = {"format": "pqsp-quartic-1", "input": [m if m.bit_length() <= 2000 else hex(m),
                                                 encode(A), encode(B), encode(C)],
           "words": [encode(t/N) for t in (C, B, A)]}
    # Nesting square roots may halve the available precision near zero.
    size = max(max(abs(t.numerator).bit_length(), t.denominator.bit_length())
               for t in (A, B, C))
    power = 2*bits+8*size+32
    scale = 1 << power
    doc["roots"] = {}

    def endpoint(q, up):
        q = max(Q(0), Q(q))
        u = q.numerator * scale**2
        f = isqrt(u // q.denominator)
        return Q(f + int(up and f*f*q.denominator < u), scale)

    def pair(k, raw):
        val = [endpoint(t, i) for i, t in enumerate(raw)]
        doc["roots"][k] = list(map(encode, val))
        return val

    pair("price", [m+1]*2)
    r, u = C/A, B/(2*A)
    if u > 0 and u*u > r:
        doc["mode"] = "centered"
        d = pair("offset", [u*u-r]*2)
        pair("imag1", [u-x for x in reversed(d)])
        pair("imag2", [u+x for x in d])
    else:
        doc["mode"] = "opposite"
        radius = pair("radius2", [r]*2)
        pair("shift", [(x-u)/2 for x in radius])
        pair("imag", [(x+u)/2 for x in radius])
    verify(src, doc, bits)
    return doc


def make(src, dest, bits=48, resume=False):
    if dest.exists():
        need(resume, "choose a fresh output or request verified resume")
        return verify(src, read(dest), bits)
    doc = optimize(src, bits)
    report_json(verify(src, doc, bits))
    with dest.open("x", encoding="utf8") as f:
        json.dump(doc, f, sort_keys=True, separators=(",", ":"))
        f.write("\n")
    return verify(src, read(dest), bits)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input", type=Path)
    ap.add_argument("proof", type=Path)
    ap.add_argument("--bits", type=int, default=48)
    ap.add_argument("--resume", action="store_true")
    a = ap.parse_args()
    need(a.input.resolve() != a.proof.resolve(), "input and proof must differ")
    result = make(read(a.input), a.proof, a.bits, a.resume)
    print(report_json(result))


if __name__ == "__main__":
    main()
