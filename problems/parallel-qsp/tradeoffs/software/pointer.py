"""Compile the bounded square lift into a count and one independent pointer.

The Fourier design uses only rational coefficients. Pointer angles are
specified by integers modulo 4q+1. The identity is checked in pointer_check.
"""
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path
import argparse
from check import insist, load
from poly import to_cheb, parse, save
from outcomes import scores
import pointer_check


def single(i, j=0, a=Q(1)):
    return {(i, j): a}


def add(*terms):
    out = defaultdict(Q)
    for term in terms:
        for k, a in term.items():
            out[k] += a
    return {k: v for k, v in out.items() if v}


def scale(term, a):
    return {k: v*a for k, v in term.items() if v*a}


def mul(*terms):
    x = single(0)
    for term in terms:
        out = defaultdict(Q)
        for (i, j), a in x.items():
            for (r, s), b in term.items():
                t = a*b/4
                for c in [i+r, abs(i-r)]:
                    for d in [j+s, abs(j-s)]:
                        out[c, d] += t
        x = {k: v for k, v in out.items() if v}
    return x


def U(m, axis=0):
    """sin(m theta) divided by sin(theta) in the T basis."""
    return {((n, 0) if not axis else (0, n)): Q(2 if n else 1) for n in range(m-1, -1, -2)}


def parts(coeff, m):
    E, S = {}, {}
    for i, t in enumerate(coeff):
        if not t:
            continue
        j, a = divmod(i, m)
        b, c = Q(m-a, m)*t, Q(a, m)*t
        E = add(E, single(a, j, b), single(m-a, j+1, c))
        # The odd part is sin(theta) sin(t) S.
        S = add(S, scale(mul(U(a), U(j, 1)), -b), scale(mul(U(m-a), U(j+1, 1)), c))
    return E, S


def lift(coeff, p):
    rx = {(0, 0): Q(1, 2), (2, 0): Q(-1, 2)}
    ry = {(0, 0): Q(1, 2), (0, 2): Q(-1, 2)}
    ep, sp = parts(coeff, p)
    h = {p: scale(add(mul(U(p), U(p), ep), mul(U(p), ry, sp)), Q(1, p*p))}
    for a in range(1, p):
        for m, shift, sign in [(p+a, p, 1), (p, p+a, -1)]:
            b = mul(U(a), single(shift))
            e, s = parts(coeff, m) if m != p else (ep, sp)
            ans = mul(rx, b, add(mul(U(m), e), mul(ry, s)))
            h[m] = add(h.get(m, {}), scale(ans, Q(sign*4*(p-a), p*p)))
    return h


def build(data):
    k, q, a = parse(data)
    insist(q >= 6 and k >= 2, "lift requires q >= 6 and k >= 2")
    choices = []
    for p in sorted({q//6, q//4, q//3, (2*q+1)//5}):
        terms = attempt(a, p, k, q)
        if terms:
            choices.append(terms)
    insist(choices, "lift exceeds count capacity")
    return min(choices, key=lambda t: t["bound"])


def attempt(a, p, k, q):
    n = k-1
    terms = []
    for m, h in lift(to_cheb(a), p).items():
        if not h:
            continue
        width = max(i for i, _ in h)
        if width >= 2*q or max(j for _, j in h) > n:
            return None
        basis = {j: scores(j, n) for j in {s for _, s in h}}
        rows = [[Q(0)]*(width+1) for i in range(n+1)]
        for (r, j), c in h.items():
            v = c*Q(2*q, 2*q-r)
            for i, b in enumerate(basis[j]):
                rows[i][r] += b*v
        bound = max(sum(map(abs, r)) for r in rows)
        terms.append(dict(step=m, rows=rows, bound=bound))
    return dict(terms=terms, bound=sum(t["bound"] for t in terms), width=p)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input", type=Path)
    ap.add_argument("output", type=Path)
    args = ap.parse_args()
    insist(args.input.resolve() != args.output.resolve(), "protect input")
    data = load(args.input)
    out = build(data)
    value = pointer_check.verify(data, out)
    save(args.output, out)
    print("certified range", value)
