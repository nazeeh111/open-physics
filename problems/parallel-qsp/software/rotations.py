#!/usr/bin/env python3
"""Independent exact audit of SU(2) gates and their Laurent response.

The first column is (a,b). Read the list in time order. After the initial
gate every subsequent gate is preceded by its selector. In parity mode
the selector is diag(z,1/z) throughout. In general mode the first m
selectors are diag(z,1), the final m are diag(1,1/z).
"""
import argparse
from fractions import Fraction as Q
from pathlib import Path

from responses import inspect
from verify import coefficients, integer, read, require


def acted(circuit, parity, degree):
    def multiply(p, q):
        return (p[0]*q[0]-p[1]*q[1], p[1]*q[0]+p[0]*q[1])

    length = degree if parity else 2*degree
    require(len(circuit) == length+1, "incorrect SU(2) sequence length")
    upper, lower = {0: (1, 0)}, {}
    denom = 1
    for i, gate in enumerate(circuit):
        a, b, c, d, f = map(integer, gate)
        require(f > 0 and a*a+b*b+c*c+d*d == f*f, "nonunitary gate")
        denom *= f
        # Keep signed physical frequencies, including all negative powers.
        if i and (parity or i <= degree):
            upper = {j+1: y for j, y in upper.items()}
        if i and (parity or i > degree):
            lower = {j-1: y for j, y in lower.items()}
        new, other = {}, {}
        for j in upper.keys() | lower.keys():
            v, w = upper.get(j, (0, 0)), lower.get(j, (0, 0))
            x, y = multiply((a, b), v)
            p, q = multiply((-c, d), w)
            new[j] = (x+p, y+q)
            x, y = multiply((c, d), v)
            p, q = multiply((a, -b), w)
            other[j] = (x+p, y+q)
        upper, lower = new, other
    return {j: (Q(x, denom), Q(y, denom)) for j, (x, y) in upper.items()}


def discrepancy(factor, circuit, shrink):
    actual = acted(circuit, factor["definite_parity"], factor["degree"])
    total = Q(0)
    for axis in (0, 1):
        # Horner composition with (z+1/z)/2, from the original power basis.
        target = {}
        for pair in reversed(factor["coefficients"]):
            t = {0: shrink*Q(pair[axis])}
            for j, a in target.items():
                for s in (j-1, j+1):
                    t[s] = t.get(s, 0)+a/2
            target = t
        total += sum(abs(target.get(j, 0)-actual.get(j, (0, 0))[axis])
                     for j in target.keys() | actual.keys())
    return total


def certify(poly, k, responses, record):
    amp, residual = inspect(poly, k, responses)
    require(record["format"] == "pqsp-rotations-1", "unknown gate convention")
    shrink = Q(record["shrink"])
    require(0 < shrink <= 1 and len(record["gates"]) == k, "invalid scaling or thread count")
    errors = [discrepancy(f, u, shrink) for f, u in zip(responses["factors"], record["gates"])]
    recovered = amp/shrink**(2*k)
    circuit_bias = 2*recovered*sum(errors)
    return recovered, errors, circuit_bias, residual+circuit_bias


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON polynomial, low power first")
    parser.add_argument("responses", type=Path)
    parser.add_argument("rotations", type=Path)
    parser.add_argument("--threads", type=int, required=True)
    args = parser.parse_args()
    amp, errs, bias, total = certify(coefficients(read(args.input)), args.threads,
                                     read(args.responses), read(args.rotations))
    print("Amplitude, worst response error, synthesis bias and total uniform error (rounded)")
    print(*(f"{float(x):.12g}" for x in (amp, max(errs), bias, total)))


if __name__ == "__main__":
    main()
