"""Construct an exact width-k allocation for the canonical three-site family.

P(t)=t^(r q) (t-a)^((k-r)(q-1)) (t+1)^(k-r), with
((1+a)/(1-a))^(q-1)=2q and 0<a<1. Each factor has degree q.
Run python3 radius.py k q r D > certificate.json. See the independent
reader radius_check.py and README.md for exact costs and normalization.
"""

import argparse
from fractions import Fraction
from math import ceil, floor

from radius_check import format_doc, inputs, parameters, verify


def balanced(n, m):
    """The two multiplicities needed to distribute m copies over n slots."""
    a, b = divmod(m, n)
    yield a, n - b
    if b:
        yield a + 1, b


def solve(k, q, r, D):
    data = inputs(k, q, r, D)
    rows = []
    s = k - r
    means = [Fraction(n, k) for n in (r * q, s * (q - 1), s)]
    if all(ceil(x - D) <= x <= floor(x + D) for x in means):
        lo = max(0, ceil(means[0] - D))
        hi = min(q, floor(means[0] + D))
        M = max(r * (q - hi), s * lo)
        for a, t in balanced(r, M):
            rows.append({"counts": [q - a, a, 0], "times": t})
        for b, t in balanced(s, M):
            rows.append({"counts": [b, q - 1 - b, 1], "times": t})
    doc = {"format": "radius-1", "input": data, "rows": rows}
    verify(k, q, r, D, doc)
    return doc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parameters(parser)
    a = parser.parse_args()
    try:
        print(format_doc(solve(a.k, a.q, a.r, a.D)))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
