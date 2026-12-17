#!/usr/bin/env python3
"""Check both transfers and their Bell bounds offline. Python 3.11 or later."""

from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
from subprocess import run
import sys

from axes import ORIGINAL, CAP, C, FLOORS

HERE = Path(__file__).resolve().parent


def data():
    paths = {f.name: f for f in HERE.glob("*.json")}
    assert set(paths) == {"roots.json", "matrix.json", "plan.json", "axes.json"}
    lines = (HERE / "SHA256SUMS").read_text().splitlines()
    assert len(lines) == len(paths)
    for row in lines:
        digest, name = row.split()
        raw = paths.pop(name).read_bytes()
        assert sha256(raw).hexdigest() == digest

        def integers(x):
            if isinstance(x, dict):
                return all(integers(v) for v in x.values())
            if isinstance(x, list):
                return all(integers(v) for v in x)
            return type(x) is int

        assert integers(json.loads(raw))
    assert not paths
    omega, header, *rows = json.loads((HERE / "matrix.json").read_bytes())

    def original_format_hash(arr):
        s = "".join(" ".join(str(x) for x in r) + "\n" for r in arr)
        return sha256(s.encode("ascii")).hexdigest()

    assert (
        original_format_hash([header] + rows)
        == "1fa344c69f919e03a7550f50a0dd8aebb4d2b33337b6849aa91a1d82f2445212"
    )
    assert (
        original_format_hash([[v] for v in omega])
        == "4ed40495d25cedbfc987d43d6960b38938046215e1a8db51294f645b509733f8"
    )
    assert ORIGINAL == [F(c, 10**15) for c in header[2:]]
    assert (
        sha256((HERE / "axes.json").read_bytes()).hexdigest()
        == "54f103a4e58df9e9853d3b27eb088d317eb0ec00a13d1775039a5985d9d3c718"
    )
    print("Data digests and both original integer tables agree.", flush=True)


def implications():
    # Cover sign rounding, weighted Gram rounding and mass projection.
    m = FLOORS
    assert len(m) == 11 and 10**12 < m[0] < min(m[1:]) <= max(m) < 1001 * 10**9
    assert C == [a * v / m[0] for a, v in zip(ORIGINAL, m[1:], strict=True)]
    rounded = F(2 * 91 * 16 * 4, 10**24)
    from_filter = F(4, 10**12)
    mass = F(4 * 16 * 100, 99 * 10**12)
    dc = F(26, 10**6) + rounded + from_filter
    df = F(640, 10**9) + rounded + from_filter + mass
    assert dc < F("0.000026001") and df < F("0.000000641")
    u = F("0.692350")
    # Same coarse signing and one sample vector for all rotations.
    assert (u - dc) * F("1.000206071") - F("0.00004950") - F(1, 10**10) > F("0.692406")
    assert (4 * 4 * 16 + 71) * 416**2 < 57_000_000
    assert u * 10**15 - 57_000_000 == 692_349_943_000_000
    mx = max(m)
    assert (u + F("0.000000641")) * 10**12 / m[0] + F(6, 10**12) * mx / m[0] < CAP
    assert CAP == F("0.692348517")
    eps = (
        F(1, 10**14)
        + F("0.00000006969") / 4
        + 12 * F("0.00000006164")
        + 10 * F("0.00000006742")
        + F(63, 2) * F("0.102119") * F("0.00000105109")
    )
    limit = F("0.692318152")
    assert (CAP + eps) / F("1.000050812") < limit
    assert limit * F("1.44442262") < 1
    d = 10**24
    n = 600_000
    score = F("0.99999825") * d - n * n
    classical = limit * d + n * n
    assert score > F("1.44442") * classical
    assert F("0.69232") * score > classical
    assert F("0.692") * score < classical
    print("All scalar implications passed.", flush=True)


def main():
    if not __debug__:
        raise SystemExit("Run without -O")
    if sys.argv[1:]:
        raise SystemExit("Usage: python3 verify.py")
    data()
    for file in (
        "transfer.py",
        "crosscheck.py",
        "axes.py",
        "potential.py",
        "cells.py",
        "rings.py",
    ):
        print("Running", file, flush=True)
        run([sys.executable, "-EuB", str(HERE / file)], cwd=HERE, check=True)
    implications()
    print(
        "Using the cited dyadic search and small-moment estimates, v_c < 0.692318152, K_G(3) > 1.44442262."
    )
    print("This calculation leaves v = 173/250 open.")


if __name__ == "__main__":
    main()
