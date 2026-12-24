#!/usr/bin/env python3
"""Export explicit bounded Gaussian-rational responses and a rigorous bias allowance.

The algebraic identities concern the unique roots in the certificate's disks.
These coefficients use their centers. Descending cancellation in large power
coefficients is not assumed when bounding the effect of this replacement.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from math import isqrt, prod
from pathlib import Path

from solve import save
from verify import certify_layers, check, coefficients, convolution, read, require


def oriented(word):
    """Negate the imaginary coordinates of selected roots to recover parity."""
    if Counter(word) != Counter((-x, y) for x, y in word):
        return list(word)
    seen = Counter()
    out = []
    for x, y in word:
        flip = x < 0 or (not x and seen[x, y] % 2)
        out.append((x, -y if flip else y))
        seen[x, y] += 1
    return out


def centers(roots, B):
    """Integer real/imaginary coefficient pairs, common denominator B^m."""
    row = [(1, 0)]
    for x, y in roots:
        nxt = [[0, 0] for _ in range(len(row)+1)]
        for j, (a, b) in enumerate(row):
            nxt[j][0] -= a*x-b*y
            nxt[j][1] -= a*y+b*x
            nxt[j+1][0] += B*a
            nxt[j+1][1] += B*b
        row = list(map(tuple, nxt))
    return row


def rational_ceil_sqrt(x, precision):
    scale = 2**precision
    square = x*scale**2
    n = isqrt(square.numerator//square.denominator)
    return Q(n+int(n*n < square), scale)


def export_solution(record, validated=None):
    if validated is None:
        validated = check(record)
    p = coefficients(record["polynomial"])
    B, z = certify_layers(p, record["roots"])
    job = record["job"]
    bits = record["roots"]["bits"]
    S = 2**(job["accuracy"]+4*len(z)+20)
    amp, relative = p[-1], Q(0)
    factors = []
    for group, (_, hi, _) in zip(job["best"]["bins"], job["best"]["norms"]):
        roots = oriented([z[i] for i in group])
        row = centers(roots, B)
        m, den = len(group), B**len(group)
        a = [B+abs(x)+abs(y) for x, y in roots]
        error = Q(prod(t+4 for t in a)-prod(a), den)
        norm = rational_ceil_sqrt(Q(hi, S), bits)+error
        require(norm > 0 and (norm-error)**2 >= Q(hi, S), "unsafe scale")
        amp *= norm**2
        relative += 2*error/norm
        coefs = [(Q(x, den)/norm, Q(y, den)/norm) for x, y in row]
        parity = all(x == y == 0 for x, y in coefs[(m+1) % 2::2])
        factors.append(dict(indices=group, degree=m, definite_parity=parity,
                            coefficients=[[str(x), str(y)] for x, y in coefs],
                            monic_scale=str(norm), monic_error=str(error)))
    product = [Q(1)]
    for f in factors:
        re, im = zip(*[(Q(x), Q(y)) for x, y in f["coefficients"]])
        abs2 = [a+b for a, b in zip(convolution(re, re), convolution(im, im))]
        product = convolution(product, abs2)
    require(len(product) == len(p), "lost degree")
    # An independent exact identity check for the center product. On [-1,1]
    # its coefficient l1 error is also a uniform error bound.
    residual = sum(abs(amp*x-y) for x, y in zip(product, p))
    require(amp >= validated["amplitude"][1], "decoder below certified norm product")
    return dict(format="pqsp-responses-1", factors=factors,
                recovery_amplitude=str(amp),
                substitution_bound=str(amp*relative),
                coefficient_bound=str(residual),
                interval_error=str(min(amp*relative, residual)),
                depth=max(f["degree"]*(1 if f["definite_parity"] else 2) for f in factors),
                queries=sum(f["degree"]*(1 if f["definite_parity"] else 2) for f in factors),
                exact_root_winner=validated["winner_proved"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    if args.output.exists():
        parser.error("choose a fresh output")
    v = export_solution(read(args.proof))
    save(v, args.output)
    require(read(args.output) == v, "readback mismatch")
    print("query depth", v["depth"], "uniform bias bound (rounded)",
          f'{float(Q(v["interval_error"])):.5g}')


if __name__ == "__main__":
    main()
