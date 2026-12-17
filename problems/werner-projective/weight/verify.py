#!/usr/bin/env python3
"""Two arithmetic checks of the seven-setting and sparse bounds."""

from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import sys

import forward
import reverse
import cosine
import polynomial

HERE = Path(__file__).resolve().parent
HASH = "713777abef20f0a6a5b7c2ee7f1ba98eec1668675f717fc7fedf0ba10b8e3c3b"


def read():
    payload = (HERE / "profiles.json").read_bytes()
    if sha256(payload).hexdigest() != HASH:
        raise ValueError("Unexpected profile file")
    d = json.loads(payload)
    assert d["K"] == 512 and d["H"] == 256 and d["slope"] == 69433543443027
    assert len(d["weights"]) == len(d["heights"]) == 9
    assert all(len(p) == 2 and all(len(x) == 1024 for x in p) for p in d["heights"])
    print("Profiles", HASH, flush=True)
    return d


def compare(a, b, k):
    assert len(a) == len(b) == 9 and reverse.S == 8 * forward.S
    assert all(len(t) == k for t in a + b)
    diff = max(
        sum(abs(64 * x - y) for x, y in zip(r, s, strict=True))
        for r, s in zip(a, b, strict=True)
    )
    delta = F(k, 1 << 40)
    assert F(diff, reverse.S**2) <= 2 * delta * (2 + delta)
    print(
        "Largest per-profile L1 difference in 10^-16 units",
        -(-diff * 10**16 // reverse.S**2),
        flush=True,
    )


def implications():
    # Majority of seven fair signs, with each of the 128 assignments present.
    q = list(product((-1, 1), repeat=7))
    for j in range(7):
        corr = sum(row[j] * (1 if sum(row) > 0 else -1) for row in q)
        assert F(corr, len(q)) == F(5, 16)
    coeff = sum(prod(row) * (1 if sum(row) > 0 else -1) for row in q)
    assert F(coeff, len(q)) == -F(5, 16)
    # The parity estimate is linear for 0 <= m <= h. Check both endpoints.
    for lam in (-1, 1):
        for m in (0, 1):
            values = [abs(sum(row) + lam * m * prod(row)) for row in q]
            assert F(sum(values), len(q)) == F(5, 16) * (7 - lam * m)
    a = F("0.69433543443027")
    e = F("0.0010485")
    v = F(173, 250)
    assert (a, e) == (cosine.A, cosine.E)
    assert a / (1 + e * F(16, 5)) > F("0.6920135") > v
    assert 0 < v * e / (a - v) < F("0.310676") < F(5, 16)
    assert (1 + e * F(16, 5)) / a < F("1.445059")
    assert e / (a - v) < F("0.448953")
    assert a / (1 + 3 * e) > F("0.692158")
    fraction = 1 - F(16, 5) * v * e / (a - v)
    assert fraction > F("0.005838")
    assert fraction / 2 > F("0.002919")
    assert 4 * fraction > F("0.02335")
    assert (a - v) / (v * e) > F("3.21879")
    print("Visibility above 0.6920135 through seven settings on one side.")
    print("A violation at 173/250 needs C(M) / sum(abs(M)) below 0.310676.")
    print("Rank, seven largest entries and eight-entry parity comparisons passed.")
    print("Unrestricted locality remains open.")


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    if sys.argv[1:]:
        raise SystemExit("Usage: python3 verify.py")
    data = read()
    with TemporaryDirectory(prefix="sparse-signs-", ignore_cleanup_errors=True) as t:
        exe = Path(t) / "forward"
        forward.build(exe)
        a = forward.moments(exe, data["H"], data["K"], data["heights"])
        tab = [[c for c, _ in row] for row in a]
        cosine.verify(data, tab)
        exe = Path(t) / "backward"
        reverse.build(exe)
        other = reverse.run(exe, data)
        polynomial.verify(data, other)
        compare(tab, other, data["K"])
    implications()


if __name__ == "__main__":
    main()
