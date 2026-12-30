"""Find certificates for the peak and worst derivative variance.

The program prints a proof to standard output. Check it with envelope_read.py.
"""

import json
from argparse import ArgumentParser
from fractions import Fraction
from heapq import heappop, heappush
from math import comb, lcm

from envelope_read import FORMAT, check, data, read


def power_polynomials(request):
    a, terms, _ = data(request)
    m = a + sum(terms)
    p = [0] * a + [1]
    for s in terms:
        copy = p + [0] * s
        for i, v in enumerate(p):
            copy[i + s] -= v
        p = copy
    coeff = [0] * (m // 2)
    for i, c in enumerate(p):
        if c:
            for j in range(1, i, 2):
                coeff[(j - 1) // 2] += (i * c * comb(i - 1, j)) << (m - i)
    h = [0] * (2 * len(coeff) + 1)
    for i, v in enumerate(coeff):
        for j, w in enumerate(coeff):
            h[1 + i + j] += v * w
            h[2 + i + j] -= v * w
    return {"peak": p, "variance": h}


def controls(p):
    n = len(p) - 1
    den = [comb(n, j) for j in range(n + 1)]
    base = lcm(*den)
    row = [0] * (n + 1)
    for j, u in enumerate(p):
        if u:
            value = u * (base // den[j])
            for i in range(j, n + 1):
                row[i] += value * comb(i, j)
    return row, base


def split(row):
    n = len(row) - 1
    a, b = [], []
    for j in range(n, -1, -1):
        a.append(row[0] << j)
        b.append(row[-1] << j)
        row = [l + r for l, r in zip(row[:-1], row[1:], strict=True)]
    return a, b[::-1]


def tree(p, bits):
    row, base = controls(p)
    low = Fraction(0)
    heap = []
    forks = set()

    def visit(code, r, d):
        nonlocal low
        low = max(low, Fraction(max(r[0], r[-1]), d))
        heappush(heap, (-Fraction(max(r), d), code, d, r))

    visit(1, row, base)
    while not low or (-heap[0][0] - low) * (1 << (bits + 5)) > low:
        _, key, d, r = heappop(heap)
        forks.add(key)
        for j, child in enumerate(split(r)):
            visit(2 * key + j, child, d << (len(r) - 1))
    path = [1]
    result = []
    while path:
        i = path.pop()
        if i in forks:
            result.append("1")
            path.extend((2 * i + 1, 2 * i))
        else:
            result.append("0")
    return "".join(result)


def certify(request, bits=48):
    check(type(bits) is int and 1 <= bits <= 512, "bits must be between 1 and 512")
    args = {k: tree(p, bits) for k, p in power_polynomials(request).items()}
    return dict(format=FORMAT, input=request, bits=bits, **args)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("window")
    p.add_argument("--bits", type=int, default=48)
    args = p.parse_args()
    proof = certify(read(args.window), args.bits)
    print(json.dumps(proof, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as error:
        raise SystemExit(str(error)) from error
