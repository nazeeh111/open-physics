#!/usr/bin/env python3
"""Optional audit of the two pinned verification archives in PRIOR.md.

No download or execution of upstream code. Uses the published intervals in
the scalar inequalities. Recomputed moments are a separate consistency test.
"""

import argparse
import json
import os
import tempfile
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile

import circles
import meridian_rows
from axes import C
from check import S, build, moments

ROOT = Path(__file__).resolve().parent
LATITUDE = "a4ceb8d96c96c253c7b3a50cf4e604451a5624910d2ccd1751d2c7f530108974"
DYADIC = "fefcddee164a2cbc33b49fa2b649d53f0a2943a6caf0543445da9a1749c8b292"


def filter_sq(b):
    # Coefficient of z^j in the square of the character sum.
    # A z^j term occurs once in each character of degree >= abs(j).
    R = len(b) - 1
    assert R == 4000 and min(b) >= 0
    q = list(b)
    for j in reversed(range(R)):
        q[j] += q[j + 1]
    z = q[:0:-1] + q
    bound = len(z) * max(z) ** 2
    nb = (bound.bit_length() + 7) // 8
    payload = int.from_bytes(b"".join(t.to_bytes(nb, "little") for t in z), "little")
    c = (payload * payload).to_bytes(nb * (4 * R + 1), "little")

    def t(j):
        return int.from_bytes(c[(2 * R + j) * nb : (2 * R + j + 1) * nb], "little")

    ans = [t(j) - t(j + 1) for j in range(2 * R + 1)]
    assert ans[0] == sum(v * v for v in b) and min(ans) >= 0
    return [(ans[j], (2 * j + 1) * ans[0]) for j in range(1, 2 * R, 2)]


U = 1 << 108


def polynomials(x, d):
    assert abs(x) <= d and d > 0
    pm = U
    p = (x * U + d // 2) // d
    yield p
    for n in range(2, 8000):
        pm, p = p, ((2 * n - 1) * x * p - (n - 1) * d * pm + n * d // 2) // (n * d)
        if n % 2:
            yield p


def verify(data, filters, law, margin):
    w = law["rows"]
    N = sum(map(sum, w))
    assert len(w) == 92 and N > 0 and min(map(min, w)) >= 0
    # Evaluate just once per column. Contraction in the Legendre energy
    # gives triangular error after n steps, independently of the latitude.
    Z = [list(polynomials(x, law["scale"])) for x in law["points"]]
    M = 10**14
    assert all(len(row) == len(Z) for row in w)
    E = 10**26
    h = [0] * 220
    r = [0] * 220
    tail = 0
    for i, row in enumerate(w):
        terms = [(q, vals) for q, vals in zip(row, Z) if q]
        if not terms:
            continue
        mass = sum(row)
        maximum = 0
        for j, (p, d) in enumerate(filters):
            n = 2 * j + 1
            center = sum(q * vals[j] for q, vals in terms)
            err = mass * n * (n + 1) // 2
            if j >= 220:
                maximum = max(maximum, -(-p * (abs(center) + err) // d))
                continue
            lo, hi, e = data[j][1][i]
            # Twice the midpoint plus/minus an integer radius.
            h[j] += center * (lo + hi)
            r[j] += abs(center) * (hi - lo) + 2 * err * max(abs(lo), abs(hi))
        remainder = M - sum(x[1][i][2] for x in data)
        assert remainder >= 0
        tail += maximum * remainder
    d = 2 * M * N * U
    c = E * filters[0][0] * (h[0] - r[0]) // (d * filters[0][1])
    rest = sum(
        -(-E * filters[j][0] * (abs(h[j]) + r[j]) // (d * filters[j][1]))
        for j in range(1, 220)
    )
    tail = -(-E * tail * 2 // d)
    print(
        "scale",
        E,
        "first",
        c,
        "finite",
        rest,
        "tail",
        tail,
        "lower",
        c - rest - tail,
        flush=True,
    )
    assert F(E, c - rest - tail) < F(margin)


def run(archive, check_profiles=True):
    def load(p):
        return json.loads(archive.read("KG3-Marseille/" + p))

    packet = "packet/certificates/rounding/"
    old = packet + "precedent/majoration3/"
    m = load(old + "model.json")
    raw = archive.read("KG3-Marseille/" + old + "individual.json")
    assert (
        sha256(raw).hexdigest()
        == "f564b9f1b9420641b70b27fe7484a0e1a917a2024f13f3d77d9b834a2bd0e886"
    )
    data = json.loads(raw)
    assert m["pairs"] == [[i, 0, 1] for i in range(92)]
    assert data["scale"] == 10**14
    data = data["data"]
    assert [j for j, _ in data] == list(range(1, 440, 2))
    wk = load(packet + "certificats/weights.json")
    rr = load(packet + "certificats/ring.json")
    assert all((i, a) == (j, wk["scale"]) for j, (i, a, p) in enumerate(wk["pairs"]))
    f = filter_sq(load(old + "v08/ordre3_maj/rotations.json")["b"])
    print("character computed", len(f), flush=True)
    verify(
        data,
        f,
        dict(rr, rows=[[p * b for b in rr["weights"]] for i, a, p in wk["pairs"]]),
        "1.4452157418528",
    )
    verify(data, f, load("law.json"), "1.445215237167")
    h = [[[4096 * v for v in r] for r in side] for side in zip(m["f"], m["g"])]
    supplied = json.loads((ROOT / "precursors.json").read_bytes())
    assert supplied["H"] == 128 and supplied["heights"] == h
    print("All 184 earlier responses match the pinned model.")
    if check_profiles:
        fd, name = tempfile.mkstemp(prefix="comparison-")
        os.close(fd)
        try:
            build(name)
            coeff = moments(name, 128, 220, h)
        finally:
            Path(name).unlink(missing_ok=True)
        worst = 0
        de = 0
        for n, layer in data:
            for i, (l, u, en) in enumerate(layer):
                x, y = coeff[i][n // 2]
                worst = max(worst, abs(2 * 10**14 * x - (l + u) * S**2))
                de = max(de, abs(10**14 * y - 2 * en * S**2))
                assert l * S**2 <= 10**14 * x <= u * S**2
                assert en * 2 * S**2 <= 10**14 * y
        print(
            "all 20240 approximate centers in the intervals",
            F(worst, 2 * S**2 * 10**14),
            F(de, 2 * S**2 * 10**14),
        )


def dyadic(archive):
    header = archive.read("rows142.txt").splitlines()[0]
    k, n, *nums = map(int, header.split())
    assert (k, n) == (35, 142) and [F(v, 10**15) for v in nums] == C
    records = archive.read("reference/cycles.csv").decode().splitlines()
    rows = [line.split(",") for line in records[1:]]
    assert len(rows) == 142 and [int(r[0]) for r in rows] == list(range(142))
    print("Dyadic header matches. Recorded cyclic nodes", sum(int(r[2]) for r in rows))
    circles.verify(archive, C)
    meridian_rows.verify(archive)
    print("Search coverage is taken from Pokutta.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("latitudes", type=Path)
    arg.add_argument("dyadic", type=Path)
    arg.add_argument("--skip-moments", action="store_true")
    a = arg.parse_args()
    for p, digest in [(a.latitudes, LATITUDE), (a.dyadic, DYADIC)]:
        assert sha256(p.read_bytes()).hexdigest() == digest
    with ZipFile(a.dyadic) as archive:
        dyadic(archive)
    with ZipFile(a.latitudes) as archive:
        run(archive, not a.skip_moments)
