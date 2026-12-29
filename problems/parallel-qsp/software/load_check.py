"""Validate a feasible k-factor cost on T_m^(2p), without an optimality claim."""

from argparse import ArgumentParser
from pathlib import Path

from cheb_power_check import fixed_bin, roots
from degree_check import bracket
from verify import integer, read, require


def parameters(spec):
    require(type(spec) is list and len(spec) == 3, "expected [m,p,[loads]]")
    m, p, loads = spec
    integer(m, 1)
    integer(p, 1)
    require(type(loads) is list and len(loads) >= 1, "nonempty loads")
    require(sum(integer(j, 1) for j in loads) == m * p, "wrong total")
    return m, p, loads


def check(doc, spec):
    m, p, loads = parameters(spec)
    require(doc["format"] == "pqsp-angle-1", "wrong format")
    require(parameters(doc["input"]) == (m, p, loads), "input mismatch")
    ticks, bits = integer(doc["ticks"], 64), integer(doc["bits"], 64)
    require(bits >= ticks, "insufficient root precision")
    c = doc["centers"]
    roots(m, c, bits)
    matrix, witnesses = doc["counts"], doc["peaks"]
    require(type(matrix) is list and type(witnesses) is list, "invalid certificate")
    require(len(loads) == len(matrix) == len(witnesses), "thread count")
    for total, col in zip(loads, matrix):
        require(type(col) is list and len(col) == m, "root count")
        require(sum(integer(x, 0) for x in col) == total, "wrong load")
    require(all(sum(v) == p for v in zip(*matrix)), "wrong multiplicities")
    # Each monic factor is scaled by 2^((m-1)*degree/m). The sum of
    # these additive logarithms is exact even when they are fractional.
    lo = hi = (2 * (m - 1) * p) << ticks
    for mult, points in zip(matrix, witnesses):
        a, b = fixed_bin(c, 0, [2 * x for x in mult], points, bits, ticks)
        lo += a
        hi += b
    return bracket(max(0, lo), hi, ticks)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("input", type=Path)
    ap.add_argument("proof", type=Path)
    args = ap.parse_args()
    lo, hi = check(read(args.proof), read(args.input))
    print("Achieved cost from", lo, "to", hi)
