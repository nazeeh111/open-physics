#!/usr/bin/env python3
"""Two rank-three tests and Hilbert-space upper bounds for IBB's integer data."""

from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import json

ROOT = Path(__file__).resolve().parent
# SHA-256 of the upstream tab-separated matrices and newline-separated signs.
# istvanmarton/IBB, commit 2da2732ac90cfa9eb52eeaff92b349fedb9d3daa, Examples/
CASES = {
    "M97": (
        97,
        97,
        1392129,
        "0862698c0673894623f72cedaec0a043af2b44d9c2f4865d469098419a9f65e0",
        "eae600ee0ffff304f3104c3d2ceb0051e6a3def5c4639c757592c362728217ec",
        "2000019.04670521",
        "2000019.04670537",
    ),
    "M81x321": (
        81,
        321,
        320975385,
        "f1dac97e326ce71020389cf197715fae1ed62a6e2cc16b64ee6268383b0c1303",
        "f66f4f729d6db73f265e518f9d056d6bd081bb6d854a35a11c6fe3afd389cc20",
        "461802238.550103",
        "461802238.550134",
    ),
}
D = 10**10
R = 10**17
T = 10**11


def need(test, reason):
    if not test:
        raise ValueError(reason)


def unit(a, b, s):
    need(type(a) == type(b) == type(s) == int and abs(s) == 1, "bad vector")
    den = T * T + a * a + b * b
    x = (2 * T * a, 2 * T * b, s * (T * T - a * a - b * b))
    need(sum(i * i for i in x) == den**2, "nonunit vector")
    return (*x, den)


def score(M, rows, cols):
    X = [unit(*p) for p in rows]
    Y = [unit(*p) for p in cols]
    z = 0
    for v, (x, y, t, d) in zip(M, X, strict=True):
        for val, (a, b, c, e) in zip(v, Y, strict=True):
            z += R * val * (x * a + y * b + t * c) // (d * e)
    return F(z, R)


def positive(B):
    # Fraction-free symmetric elimination. Positive leading principal minors.
    prev = 1
    for i, row in enumerate(B):
        p = row[i]
        need(p > 0, "nonpositive pivot")
        for j in range(i + 1, len(B)):
            for k in range(j, len(B)):
                t, rem = divmod(p * B[j][k] - row[j] * row[k], prev)
                need(rem == 0, "inexact elimination")
                B[j][k] = t
        prev = p


def ceiling(M, p, q):
    m = len(M)
    n = len(M[0])
    need(
        len(p) == m and len(q) == n and all(type(v) == int and v > 0 for v in p + q),
        "bad dual",
    )
    B = [[0] * m for _ in range(m)]
    for i, x in enumerate(M):
        for j in range(i, m):
            B[i][j] = -sum(R * D * a * b // c for a, b, c in zip(x, M[j], q))
        # Each entry of the Schur complement costs <n units. A diagonal
        # charge of m*n suffices for all directions by Cauchy-Schwarz.
        B[i][i] += (R // D) * p[i] - m * n
    positive(B)
    return F(sum(p) + sum(q), 2 * D)


def verify(name, data):
    m, n, target, A, H, low, high = CASES[name]
    M = data["M"]
    a = data["a"]
    need(
        len(M) == m
        and all(len(row) == n and all(type(x) == int for x in row) for row in M),
        "dimensions",
    )
    need(
        len(a) == m and all(type(x) == int and abs(x) == 1 for x in a), "invalid signs"
    )
    need(
        sha256(
            "".join("\t".join(map(str, row)) + "\n" for row in M).encode()
        ).hexdigest()
        == A,
        "matrix mismatch",
    )
    need(
        sha256("".join(str(x) + "\n" for x in a).encode()).hexdigest() == H,
        "strategy mismatch",
    )
    C0 = sum(abs(sum(x * y for x, y in zip(a, col))) for col in zip(*M))
    need(C0 == target, "sign value")
    l = score(M, data["x"], data["y"])
    u = ceiling(M, data["p"], data["q"])
    print(name, "attained sign value", C0, "vector endpoints", l, u, flush=True)
    need(F(low) < l <= u < F(high), "vector values")
    need(173 * u < 250 * C0, "threshold comparison")
    if name == "M97":
        need(F(high) < F("1.4366621532239") * C0, "M97 ratio")
    else:
        need(F(low) > F("1.4387465834805") * C0, "M81 ratio lower")
        need(F(high) < F("1.4387465834807") * C0, "M81 ratio upper")
    print(
        "relative to attained signs, scaled by 10^13:",
        10**13 * l // C0,
        -(-(10**13) * u // C0),
    )
    print("strictly below the target, with no assumption of sign optimality")


if __name__ == "__main__":
    data = json.loads((ROOT / "matrices.json").read_text())
    for name in CASES:
        verify(name, data[name])
