#!/usr/bin/env python3
"""Power-first construction for entropy with a promised spectral cutoff.

All proposals are integers on a dyadic mesh. See entropy_check.py for a
separate proof of the actual errors, signs, dictionary bound and charges.
"""
from argparse import ArgumentParser
from pathlib import Path

from solve import save
from verify import read, require


def series(k, c, d, B):
    """Approximate Taylor root, using 2k P' A = P A'. No floats."""
    q, a = B, [B*c]
    for i in range(d):
        a.append(((2*i+k-1)*a[-1]-q)//(2*i+2))
        q = (2*i+k-1)*q//(2*i+2)
    p = [B]
    for n in range(1, d+1):
        t = sum((n-(2*k+1)*i)*p[i]*a[n-i] for i in range(n))
        div = 2*k*n*a[0]
        p.append(max(0, (t+div//2)//div))
    return p


def compress(p, width):
    """Horner substitution with absorption at the two edges of the frequency band."""
    row = [0]*(width+1)
    for a in reversed(p):
        nxt = [a+(row[0]+row[1])//2]
        nxt.extend((x+2*y+z)//4 for x, y, z in zip(row, row[1:], row[2:]+[0]))
        row = nxt
    return row


def design(k, c, cutoff, degree, width, bits=80):
    require(k in (2, 3) and 1 < cutoff and c >= 1 and 0 < width <= degree and bits >= 16,
            "unsupported entropy parameters")
    p = series(k, c, degree, 1 << bits)
    v = compress(p, width)
    return dict(format="pqsp-entropy-1", threads=k, offset=c, cutoff=cutoff,
                order=degree, width=width, bits=bits, taylor=p, response=v)


def main():
    from entropy_check import verify, show
    p = ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--threads", "-k", type=int, required=True)
    p.add_argument("--cutoff", type=int, required=True, help="reciprocal lower spectral cutoff")
    p.add_argument("--offset", type=int, required=True)
    p.add_argument("--order", type=int, required=True)
    p.add_argument("--width", type=int, required=True, help="half the response degree")
    p.add_argument("--bits", type=int, default=80)
    a = p.parse_args()
    if a.output.exists():
        p.error("choose a fresh file")
    params = (a.threads, a.offset, a.cutoff, a.order, a.width, a.bits)
    obj = design(*params)
    result = verify(obj, params)
    save(obj, a.output)
    require(read(a.output) == obj, "readback failed")
    show(result)


if __name__ == "__main__":
    main()
