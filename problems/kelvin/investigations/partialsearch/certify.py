"""Certify polynomial fields on both sides of the graded reference walls."""

import json
import os
import subprocess
import sys
import tempfile
from collections import defaultdict
from fractions import Fraction as F
from math import comb, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "proofs"))
import curved as c

W = 2**35
SCALE = 10**8
REPORT = 10**12
GRADE = HERE.parent / "refinement" / "graded66.json"
SHIFT = F(-2241748043000649842315946112171, 4157550941451477476747942559810000000000000)


def form(site, coefficients):
    """Components in physical coordinates relative to the site."""
    rows = []
    for r in range(3):
        row = {}

        def put(l, powers, v, row=row):
            key = tuple(powers[(a - l) % 3] for a in range(3))
            assert key not in row
            row[key] = v

        for code, i, j, k, v in coefficients:
            if site < 2:
                if code == "p":
                    if site == 1:
                        j, k = k, j
                    put(r, (2 * i + 1, 2 * j, 2 * k), v)
                continue
            b = site // 2 - 1
            if r == b and code == "m":
                put(b, (2 * i + 1, 2 * j, 2 * k), v)
                if j != k:
                    put(b, (2 * i + 1, 2 * k, 2 * j), v)
            if r != b and code == "n":
                if r == (b + 1) % 3:
                    put(b, (2 * i, 2 * j + 1, 2 * k), v)
                else:
                    put(b, (2 * i, 2 * k, 2 * j + 1), v)
        rows.append(row)
    return rows


def verify_forms(forms):
    div = []
    for i, rows in enumerate(forms):
        derivatives = defaultdict(int)
        for j, row in enumerate(rows):
            for key, w in row.items():
                assert all(k % 2 == (u == j) for u, k in enumerate(key))
                a = tuple(k - (u == j) for u, k in enumerate(key))
                derivatives[a] += key[j] * w
        div.append(F(derivatives.pop((0, 0, 0)), SCALE))
        assert not any(derivatives.values())
        # Oddness in the output coordinate accounts for all the signs.
        for p, _, targets in c.GROUP:
            for j, row in enumerate(forms[targets[i]]):
                target = {tuple(a[k] for k in p): w for a, w in rows[p[j]].items()}
                assert row == target
    assert div == [div[0]] * 2 + [div[2]] * 6
    return div[0], div[2]


def root_bounds(a):
    r = isqrt(a.numerator * REPORT**2 // a.denominator)
    return F(r, REPORT), F(r + 1, REPORT)


def geometry():
    p, n, q, entries = c.build(GRADE)
    assert p == n == 6
    corrected, shift = c.fix(p, n, q, entries)
    assert shift == SHIFT
    parts = c.split(p, n)
    out = []
    lo = hi = 0
    weights = {c.idx(t): c.multi(t) for t in c.exps(10)}
    for (z, m, new, den), (t, r, old) in zip(corrected, entries, strict=True):
        assert z == t and m == r
        i = c.O.index(z[0])
        j = c.O.index(c.reverse(z)[0])
        for k, part in enumerate(parts):
            B, Q = (new, den) if k == 0 else (old, q)
            X = [B[a] for a in part]
            _, J = c.geom(p, X)
            controls = [tuple(F(v.get(a, 0), b) for v in J) for a, b in weights.items()]
            scale = max(abs(s) for v in controls for s in v)
            assert scale > 0
            if i < 2:
                # Bound the area between the norm of the integral and the
                # integral of the interpolated control norms.
                mean = tuple(sum(col) for col in zip(*controls))
                f = F(m, 2 * 11 * 12 * Q**2)
                lo += f * root_bounds(c.dot(mean, mean))[0]
                hi += f * sum(root_bounds(c.dot(v, v))[1] for v in controls)
            record = [i, j]

            def emit(x, record=record):
                b = W * x
                record.extend((b // 1, -((-b) // 1)))

            for offset in ((0, 0, 0), z[1]):
                for col, shift in zip(zip(*X), offset):
                    for x in col:
                        emit(F(x, Q) - F(shift, 2))
            for col in zip(*controls):
                for x in col:
                    emit(x / scale)
            out.append(" ".join(map(str, record)))
    assert len(out) == 288
    print("Twelve-face chamber area x 10^6", lo * 10**6 // 1, -((-hi) * 10**6 // 1), flush=True)
    return "\n".join(out), lo, hi


def run(exe, data, degree, radial):
    coeffs = json.loads((HERE / "coefficients.json").read_text())[str(degree)]
    forms = [form(i, coeffs) for i in range(8)]
    d12, d14 = verify_forms(forms)
    header = [f"{W} {degree} {radial} {SCALE} 288"]
    for rows in forms:
        for row in rows:
            header.append(str(len(row)))
            header.extend(" ".join(map(str, (*k, v))) for k, v in row.items())
    stream = "\n".join(header + [data]) + "\n"
    res = subprocess.run([exe], input=stream, check=True, text=True, stdout=subprocess.PIPE)
    norms, jumps, R, H = map(int, res.stdout.split())
    assert norms == 288 * 2 * radial * comb(6 * degree + 2, 2)
    assert jumps == 288 * comb(6 * degree + 12, 2)
    print("Degree and radial degree", degree, radial)
    print("Controls checked for norm and jump", norms, jumps)
    print("Squared norm upper and squared jump lower x 10^12", R, H)
    assert H > 0
    divisor = F(isqrt(H), 10**6)
    cmax = root_bounds(F(R, REPORT))[1] / divisor
    d12 /= divisor
    d14 /= divisor
    mean = (d12 + 3 * d14) / 4
    print("Field divisor", divisor)
    print(
        "Upper ceilings x 10^6 for norm, d12, d14, mean",
        *(-((-a) * 10**6 // 1) for a in (cmax, d12, d14, mean)),
        flush=True,
    )
    return cmax, d12, d14


def claims(lo, hi, seventh):
    # The mean area of the graded reference was certified separately.
    smin, smax = F("5.28833899") / 2, F("5.288339") / 2
    assert F("5.25") < lo <= hi < F("5.26")
    c, D, M = F(".6151"), F("2.87"), F("3.549")
    radius, a, b = seventh
    mean = (a + 3 * b) / 4
    assert radius <= c and max(a, b) <= D
    assert smax <= mean <= F("2.667") and 0 <= a - mean <= F(".24")
    assert mean + smax / 3 <= M and D <= M
    assert (
        max(abs(x / 2 - y - h * (a - mean)) for x in (lo, hi) for y in (smin, smax) for h in (0, 1))
        < F(".26")
        < F(".06") * lo
    )
    # gamma^3 = 36 pi. Cubing avoids all rounding in the volume tests.
    gamma3 = 36 * F("3.14159")

    def test(coefficient, cap, cost):
        assert coefficient**3 * gamma3 > cap * cost**3

    test(1 - c, F(1, 7), M + F(".011"))
    test(1 - c, F(".144"), M + F(".002"))
    test(1 - c + F(".7") * (c - F(".5")), F(1, 4), M)
    test(1 - c, F(1, 4), D + F(".08"))
    test(1 - F(".708"), F(".15"), smax)
    print("Verified the divergence, perimeter and volume comparisons")


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    temp = ROOT / ".scratch" / "partialsearch"
    temp.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=temp, delete=False) as f:
        exe = Path(f.name)
    try:
        # Use a fresh output name even on systems where a temporary
        # subdirectory cannot be removed by the process.
        exe.unlink()
        flags = ["-std=c++17", "-Wall", "-Wextra", "-O3", "-ftrapv", "-fno-modules"]
        subprocess.run(
            [os.environ.get("CXX", "c++"), *flags, str(HERE / "enclose.cpp"), "-o", str(exe)],
            env=dict(os.environ, TMPDIR=str(temp)),
            check=True,
        )
        data, lo, hi = geometry()
        run(exe, data, 5, 12)
        seventh = run(exe, data, 7, 12)
        claims(lo, hi, seventh)
    finally:
        exe.unlink(missing_ok=True)


if __name__ == "__main__":
    main()
