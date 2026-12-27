#!/usr/bin/env python3
"""Independent arithmetic replay for even quartics in a Chebyshev signal.

The interpolation and three-frequency theorems justify optimality.
This module checks their hypotheses and radical enclosures by squaring.
It neither imports the producer nor evaluates a square root.
"""
import argparse
import json
import re
from fractions import Fraction as Q
from pathlib import Path


def need(test, why):
    if not test:
        raise ValueError(why)


def number(v):
    if type(v) is int:
        return Q(v)
    if type(v) is str and re.fullmatch(r"-?0x(?:0|[1-9a-f][0-9a-f]*)(?:/0x[1-9a-f][0-9a-f]*)?", v):
        return Q(*(int(t, 16) for t in v.split("/")))
    need(type(v) is str and re.fullmatch(r"-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?", v),
         "expected a rational integer or fraction")
    return Q(v)


def encode(q):
    """Write huge fractions in base sixteen without changing runtime limits."""
    q = Q(q)
    if max(q.numerator.bit_length(), q.denominator.bit_length()) > 2000:
        return hex(q.numerator) + ("/"+hex(q.denominator) if q.denominator != 1 else "")
    return str(q)


def report_json(data):
    def value(v):
        if isinstance(v, Q):
            return encode(v)
        if type(v) is int and v.bit_length() > 2000:
            return hex(v)
        if type(v) is tuple:
            return list(map(value, v))
        return v
    return json.dumps({k: value(v) for k, v in data.items()}, sort_keys=True)


def read(path):
    def strict(items):
        obj = dict(items)
        need(len(obj) == len(items), "duplicate key")
        return obj
    return json.loads(Path(path).read_text(encoding="utf8"), object_pairs_hook=strict)


def parse(src):
    need(type(src) is list and len(src) == 4, "expected [m,A,B,C]")
    m = src[0]
    if type(m) is str and re.fullmatch("0x[1-9a-f][0-9a-f]*", m):
        m = int(m, 16)
    need(type(m) is int and m >= 1, "positive order")
    A, B, C = map(number, src[1:])
    need(A > 0 and C >= 0 and (B >= 0 or B*B <= 4*A*C),
         "need a positive leading term and whole-line nonnegativity")
    return m, A, B, C


def ceiling(q):
    return -(-q.numerator // q.denominator)


def verify(src, doc, bits=48):
    """Return bounds on ideal quantities, not gate or device guarantees."""
    m, A, B, C = parse(src)
    need(type(bits) is int and 1 <= bits <= 1024, "requested precision")
    need(type(doc) is dict and set(doc) == {"format", "input", "mode", "roots", "words"},
         "proof fields")
    need(doc["format"] == "pqsp-quartic-1" and parse(doc["input"]) == (m, A, B, C),
         "wrong version or input")
    N = max(C, A+B+C)
    need(N > 0, "zero normalization")
    # In coordinates 1,T_{2m},T_{4m} the columns are
    # (1,0,0), (1/2,1/2,0), (3/8,1/2,1/8).
    w = doc["words"]
    need(type(w) is list and len(w) == 3, "expected three coefficients")
    w0, w1, w2 = map(number, w)
    need(8*N*w0+4*N*w1+3*N*w2 == 8*C+4*B+3*A and
         N*(w1+w2) == B+A and N*w2 == A, "word identity")
    roots = doc["roots"]
    need(type(roots) is dict, "radical data")
    touched = set()

    def root(name, lo, hi):
        need(name in roots, "missing " + name)
        box = roots[name]
        need(type(box) is list and len(box) == 2, "radical interval")
        l, u = map(number, box)
        need(0 <= l <= u and l*l <= max(0, lo) <= hi <= u*u, "bad bound for " + name)
        need((u-l)*(1 << bits) <= max(1, l), "imprecise root")
        touched.add(name)
        return l, u

    h0, h1 = root("price", m+1, m+1)
    h = (h0, h1)
    # A physical signal is t=T_m(x). The common positive scaling
    # for the two factors is (A/N)^(1/4).
    if B > 0 and B*B > 4*A*C:
        need(doc["mode"] == "centered", "wrong branch")
        d = (B*B-4*A*C)/(4*A*A)
        d0, d1 = root("offset", d, d)
        u = root("imag1", B/(2*A)-d1, B/(2*A)-d0)
        v = root("imag2", B/(2*A)+d0, B/(2*A)+d1)
        # Here u^2+v^2=B/A, u^2 v^2=C/A exactly by the defining roots.
        # Both maxima are at |t|=1.
        heights = (sum(x*x for x in ab) for ab in zip(u, v))
        z0, z1 = heights
        need(z0 <= B/A <= z1 and (u[0]*v[0])**2 <= C/A <= (u[1]*v[1])**2,
             "sum or product of offsets")
        direct = (Q(1), Q(1))
    else:
        need(doc["mode"] == "opposite", "wrong branch")
        r0, r1 = root("radius2", C/A, C/A)
        a = root("shift", r0/2-B/(4*A), r1/2-B/(4*A))
        b = root("imag", r0/2+B/(4*A), r1/2+B/(4*A))
        need(2*A*(b[0]**2-a[1]**2) <= B <= 2*A*(b[1]**2-a[0]**2) and
             A*(a[0]**2+b[0]**2)**2 <= C <= A*(a[1]**2+b[1]**2)**2,
             "opposite identity")
        # At the Lobatto nodes interpolation gives
        # (L-H_-)(L-H_+) >= 0. H_- is excluded by the full norm
        # or coincides with H_+. Both chosen factors attain H_+.
        lo, hi = ((1+r+2*s)**2*A/N for r, s in zip((r0, r1), a))
        direct = (max(Q(1), lo), hi)
    need(touched == set(roots), "unused radical")
    price = tuple((w0+h_i*(abs(w1)+w2))**2 for h_i in h)
    for lo, hi in (direct, price):
        need(1 <= lo <= hi and (hi-lo)*(1 << bits) <= lo, "objective precision")
    words = w0+abs(w1)+w2
    # Mixed parity costs twice the degree in the chosen walk compilation.
    depth = m if m % 2 == 0 or (B == C == 0) else 2*m
    query = depth+m if m % 2 and C == 0 and B > 0 else 2*depth
    trials = ceiling(73780 * direct[1]**2)
    wt = ceiling(73780 * words**2)
    return {"exact": True, "order": m, "degree": 4*m, "denominator": N,
            "direct_A": direct, "direct_depth": depth,
            "direct_W": tuple((1+depth)*x*x for x in direct),
            "direct_trials": trials, "direct_copies": 2*trials,
            "direct_queries": query*trials, "word_A": words, "word_W": price,
            "word_depth": m, "word_trials": wt, "word_copies": 2*wt,
            "word_expected_queries": wt*m*(abs(w1)+2*w2)/words}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input", type=Path)
    ap.add_argument("proof", type=Path)
    ap.add_argument("--bits", type=int, default=48)
    args = ap.parse_args()
    print(report_json(verify(read(args.input), read(args.proof), args.bits)))


if __name__ == "__main__":
    main()
