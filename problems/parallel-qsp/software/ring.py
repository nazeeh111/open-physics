#!/usr/bin/env python3
"""Construct a direct optimum for the supported one- and two-fold rings.

The floating-point part proposes a partition only. A separate arithmetic
checker must certify it before a file can be written.
"""
from argparse import ArgumentParser
import json
from math import cos, fsum, log1p, pi
from pathlib import Path
from ring_check import parse, read, summary, verify


def balanced(ids, number, scores):
    out = [[] for _ in range(number)]
    running = [0.0]*number
    ids = sorted(ids, key=scores.__getitem__)
    for i in range(0, len(ids), number):
        order = sorted(range(number), key=running.__getitem__, reverse=True)
        for j, slot in zip(ids[i:i+number], order):
            out[slot].append(j)
            running[slot] += scores[j]
    return [sorted(g) for g in out]


def proposals(src):
    d, k, p, m, c, r = parse(src)
    c, r = float(c), float(r)
    ids = sorted(range(m), key=lambda j: abs(4*j+1-2*m))
    # Each score is the log of an endpoint ratio for a complete block.
    score = []
    for j in range(m):
        t = cos(2*pi*(j+0.25)/m)
        score.append(0.5*log1p(4*(c+r*t)/((1-c)**2+r*r-2*(1-c)*r*t)))
    cut = m*(k-p)//k
    choices = {0}
    s = fsum(score[j] for j in ids[:cut])
    # The smallest block may leave too much imbalance in occupied bins.
    # Try the integer exchange counts close to the middle of the slack.
    if s < 0 and r:
        target = min(0, 0.5*(fsum(score)-p*log1p(d*m//k)/d))
        for i in range(m-cut):
            s += score[ids[-1-i]]-score[ids[i]]
            if s >= target:
                choices.update({i, i+1})
                break
    for v in sorted(choices):
        left = ids[v:cut]+ids[m-v:]
        right = ids[:v]+ids[cut:m-v]
        groups = balanced(left, k-p, score)+balanced(right, p, score)
        yield dict(format="pqsp-rings-1", input=src, bins=groups)


def solve(src, bits=60):
    why = []
    for doc in proposals(src):
        try:
            return doc, verify(src, doc, bits)
        except ValueError as err:
            why.append(str(err))
    raise ValueError("no certified candidate: "+", ".join(why))


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("input", type=Path)
    ap.add_argument("proof", type=Path)
    ap.add_argument("--bits", type=int, default=60)
    ap.add_argument("--resume", action="store_true",
                    help="verify and reuse a completed proof if present")
    args = ap.parse_args()
    src = read(args.input)
    if args.proof.exists():
        if not args.resume:
            ap.error("proof already exists, choose another name or use --resume")
        print(summary(verify(src, read(args.proof), args.bits)))
        return
    doc, report = solve(src, args.bits)
    with args.proof.open("x", encoding="utf-8") as out:
        out.write(json.dumps(doc, sort_keys=True, separators=(",", ":"))+"\n")
    print(summary(report))


if __name__ == "__main__":
    main()
