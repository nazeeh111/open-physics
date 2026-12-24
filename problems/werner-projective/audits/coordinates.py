"""Re-evaluate both scores by moment sums in the exact coefficient tables.

Assumes only the direction enclosures from the finite verification for the
vector score. The all-positive signing uses the integer data alone.
"""

import json
from fractions import Fraction as F
from hashlib import sha256
from math import comb
from pathlib import Path

N = 2048
P = 2 * N
S = 2**128
T = 2**80
SIZE = N * N
DIGEST = "8486d5a3139b7ab60f8c19afa8931e5944351cdbd8e1d1d76c348a6ca775bd9a"


def matrix():
    b = (Path(__file__).resolve().parents[1] / "violation" / "matrix.json").read_bytes()
    assert sha256(b).hexdigest() == DIGEST
    q = json.loads(b)
    lat = q["latitude"]
    assert len(lat) == N // 2 and len(q["kernel"]) == 6
    assert all(w > 0 and z * z + r * r <= 2 * S * S for _, z, r, w in lat)
    quarter = q["azimuth"]
    assert len(quarter) == N // 2 + 1 and quarter[-1] == 0 and quarter[0] == S
    # Concatenate the four quadrants, using the left endpoint of each one.
    half = quarter[:-1] + [-v for v in reversed(quarter[1:])]
    lon = half + [-v for v in half]
    assert len(lon) == P and max(map(abs, lon)) == S
    return lat, lon, [F(v, S) for v in q["kernel"]]


def moments(lat, lon):
    # Each longitude difference occurs P times per ordered latitude pair.
    c = [sum(x**k for x in lon) for k in range(13)]
    assert c[0] == P and not any(c[1::2])
    out = []
    for m in range(13):
        value = F(0)
        for k in range(0, m + 1, 2):
            a = sum(w * z ** (m - k) * r**k for _, z, r, w in lat)
            value += F(P * comb(m, k) * c[k] * a * a, S ** (2 * m + k + 2))
        out.append(value)
    assert out[0] == F(P * sum(w for _, _, _, w in lat), S) ** 2
    assert abs(out[0] - 1) < F(1, 2**100)
    return out


def decimal_interval(name, a, b):
    assert 0 < a < b
    # Print endpoints in trillionths, rounded out.
    print(name, a * 10**12 // 1, -(-b * 10**12 // 1))


def main():
    if not __debug__:
        raise SystemExit("Keep Python assertions enabled.")
    lat, lon, terms = matrix()
    m = moments(lat, lon)
    # The exact sum for the pre-floor scores, using the tabulated dot products.
    degrees = range(1, 12, 2)
    scalar = T * sum(v * m[j] for j, v in zip(degrees, terms, strict=True))
    vector = T * sum(v * m[j + 1] for j, v in zip(degrees, terms, strict=True))
    bound = sum(abs(v) * 2**j for j, v in zip(degrees, terms, strict=True))
    # The table dot product differs from the true one by at most 5/S.
    # Charge the change against a bound for the total absolute weight.
    dot_error = T * m[0] * bound * F(5, S)
    assert dot_error < 1
    # Each floor costs less than one and can only decrease the all-positive sum.
    lower = scalar - SIZE**2
    upper = scalar
    lo = vector - dot_error - SIZE**2
    hi = vector + dot_error + SIZE**2
    ideal = F(4196350, 4196353) ** 2
    assert abs(vector / T - ideal) < F(1, 10**29)
    assert T * ideal - 2**45 < lo < hi
    cap = T * 691999 // 10**6 + 2**45
    assert 0 < lower < upper < cap and 173 * lo > 250 * cap
    print("Scores divided by 2^80 in trillionths")
    decimal_interval("All-positive signs", lower / T, upper / T)
    decimal_interval("Unit-vector score", lo / T, hi / T)
    decimal_interval(
        "All-positive score divided by vector score", lower / hi, upper / lo
    )
    print("Vector lower bound confirmed independently of the taper identity.")
    print("The all-positive signs give a lower bound on the classical maximum.")


if __name__ == "__main__":
    main()
