"""Two integer projections for the four-variable inequality, using sphere lemmas A and B."""

import json
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

import forward
import reverse
from square import multipliers

ROOT = Path(__file__).resolve().parent
HASH = "3a79a9efc54f0866cdedaf45182875999f48a02bc804d6eb71fb55cb9a9a01eb"
V = F(692002, 10**6)
D = 10**12
K = 512
DELTA = F(K, 1 << 40)
CHARGE = DELTA * (2 + DELTA)


def read():
    b = (ROOT / "profiles.json").read_bytes()
    if sha256(b).hexdigest() != HASH:
        raise ValueError("Unexpected input")
    d = json.loads(b)
    assert d["K"] == K and d["H"] == 256 and d["scale"] == D
    assert len(d["heights"]) == 26
    assert len(d["laws"]) == len(d["coefficients"]) == 2
    assert all(len(z) == 2 and all(len(y) == 1024 for y in z) for z in d["heights"])
    assert all(
        len(w) == 26 and all(type(t) is int and t >= 0 for t in w) for w in d["laws"]
    )
    assert all(3700 * D < sum(w) < 4000 * D for w in d["laws"])
    assert all(a + b > 0 for a, b in zip(*d["laws"], strict=True))
    assert all(
        len(r) == K and all(type(x) is int for x in r) for r in d["coefficients"]
    )
    print("Profiles and coefficients", HASH, flush=True)
    return d


def first(data, tmp):
    exe = tmp / "ascending"
    forward.build(exe)
    a = forward.moments(exe, data["H"], K, data["heights"])
    table = [[v for v, _ in row] for row in a]
    den, H = forward.filter_scores(K)
    assert len(H) == K and len(table) == 26
    for w, c in zip(data["laws"], data["coefficients"], strict=True):
        gap = F(0)
        for j, (col, m) in enumerate(zip(zip(*table, strict=True), H, strict=True)):
            q = sum(u * v for u, v in zip(col, w, strict=True))
            exact = F(q * m, den * forward.S**2)
            bias = V * sum(w) if j == 0 else 0
            gap += abs(exact - bias - c[j])
        error = (gap + sum(w) * CHARGE) / D
        assert error < F(1, 10**5), error
        print("Ascending error ceiling in 10^-12 units", -(-D * error // 1), flush=True)
    return table


def second(data, tmp):
    exe = tmp / "descending"
    reverse.build(exe)
    table = reverse.run(exe, dict(data, weights=[1] * 26))
    assert len(table) == 26 and len(multipliers(K)) == K
    for law, target in zip(data["laws"], data["coefficients"], strict=True):
        total = sum(law)
        residual = F(0)
        for j, (lo, hi, den) in enumerate(multipliers(K)):
            col = sum(row[j] * a for row, a in zip(table, law, strict=True))
            val = target[j] + (V * total if j == 0 else 0)
            residual += max(abs(F(col * u, den * reverse.S**2) - val) for u in (lo, hi))
        err = residual / D + F(total, D) * CHARGE
        assert err * 100000 < 1
        print("Descending error ceiling in 10^-12 units", -(-err * D // 1), flush=True)
    return table


def compare(a, b):
    assert all(len(x) == K for x in a + b)
    scale = reverse.S**2 // forward.S**2
    assert scale * forward.S**2 == reverse.S**2
    diff = max(
        sum(abs(scale * x - y) for x, y in zip(s, t, strict=True))
        for s, t in zip(a, b, strict=True)
    )
    assert F(diff, reverse.S**2) <= 2 * CHARGE
    assert 10**16 * diff <= 785 * reverse.S**2
    print(
        "Maximum per-pair difference ceiling in 10^-16 units",
        -(-diff * 10**16 // reverse.S**2),
        flush=True,
    )


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    data = read()
    with TemporaryDirectory(prefix="rank-proof-", ignore_cleanup_errors=True) as name:
        a = first(data, Path(name))
        b = second(data, Path(name))
    compare(a, b)
    print("Both projection checks passed.", flush=True)


if __name__ == "__main__":
    main()
