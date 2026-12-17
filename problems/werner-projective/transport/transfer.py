"""A positive transfer to Pokutta's 416 by 832 rule. Python standard library."""

import json
from math import factorial, isqrt
from pathlib import Path
from hashlib import sha256

from bounds import (
    Box,
    D,
    FINE,
    ODD,
    ONE,
    RINGS,
    S,
    ZERO,
    chi,
    fejer,
    filter_moments,
    gauss,
    longitude,
)

ROOT = Path(__file__).resolve().parent
T = 10**24
BASIS = [(l, m) for l in ODD for m in range(l + 1)]
BASIS.extend([(l, -m) for l, m in BASIS if m > 0])
DEGREES = [[l for l in ODD if l >= m] for m in range(22)]
ROWS, DIM = 142, 253


def read(name):
    return json.loads((ROOT / name).read_bytes())


def matrix():
    omega, header, *raw = read("matrix.json")
    assert len(raw) == len(omega) == ROWS and len(BASIS) == DIM
    assert header[:2] == [35, 142] and len(header) == 12
    assert sum(omega) == 10**12 and min(omega) > 0
    assert all(len(row) == 4 + DIM for row in raw)
    a = [row[4:] for row in raw]
    assert sum(1 + isqrt(sum(x * x for x in row)) for row in a) < 4 * D
    return a, omega


def round1(x):
    y = x.below(T)
    assert y * S <= x.lo * T <= x.hi * T <= (y + 2) * S
    return y


def constants():
    # Normalized associated Legendre recurrence. Include even degrees here.
    c = []
    for m in range(22):
        f = Box.rat(2 * m + 1, factorial(2 * m)).sqrt()
        diag = f.scale(factorial(2 * m), 2**m * factorial(m))
        seq = []
        for l in range(m + 1, 22):
            a = Box.rat(4 * l * l - 1, l * l - m * m).sqrt()
            b = (
                Box.rat((l - 1) ** 2 - m * m, (2 * l - 1) * (2 * l - 3)).sqrt()
                if l > 1
                else ZERO
            )
            seq.append((a, a * b))
        c.append((diag, seq))
    return c


COEF = constants()


def amplitudes(z, r):
    cols = []
    power = ONE
    for m, (diag, seq) in enumerate(COEF):
        old, val = ZERO, diag * power
        row = [val] if m % 2 else []
        for j, (a, b) in enumerate(seq, m + 1):
            old, val = val, (a * z) * val - b * old
            if j % 2:
                row.append(val)
        assert len(row) == len(DEGREES[m])
        cols.append(row)
        power = -(power * r)
    return cols


def add_squares(gram, a, b):
    for i, (x, y) in enumerate(zip(a, b)):
        row = gram[i]
        for j in range(i + 1):
            row[j] += x * a[j] + y * b[j]


def gram(plan, coarser, mu):
    # Fine latitudes use the northern half. Negative latitudes are reflected.
    assert len(plan) == FINE // 2
    mass = [ZERO] * (RINGS // 2)
    data = [amplitudes(z, r) for z, r, w in coarser]
    poles = [v for z, r, v in coarser]
    rings = data + [
        [[x.scale((-1) ** (m + 1)) for x in block] for m, block in enumerate(v)]
        for v in data[::-1]
    ]
    blocks = [[[0] * len(ds) for l in ds] for ds in DEGREES]
    gain = {l: mu[l].inv() for l in ODD}
    target = {l: chi(l) * gain[l] for l in ODD}
    factors = [longitude(m) for m in range(22)]
    for j, ((z, r, w), (c, start, *p)) in enumerate(zip(fejer(), plan, strict=True)):
        assert 0 < c <= D and 0 <= start < start + len(p) <= RINGS
        assert min(p) > 0 and len(p) <= 3 and sum(p) == D
        for k, v in enumerate(p, start):
            i = min(k, RINGS - 1 - k)
            mass[i] = mass[i] + w.scale(v, D)
        U = amplitudes(z, r)
        sw = w.sqrt()
        for m, ds in enumerate(DEGREES):
            a, q = factors[m]
            ang = Box.rat(c, D).power(m * m)
            avg = [ZERO] * len(ds)
            for k, v in enumerate(p, start):
                avg = [b + x.scale(v, D) for b, x in zip(avg, rings[k][m])]
            f = [x * ang * gain[l] for x, l in zip(avg, ds)]
            e = [round1(sw * (a * x - y * target[l])) for x, y, l in zip(f, U[m], ds)]
            sq = (w * q).sqrt()
            add_squares(blocks[m], e, [round1(sq * x) for x in f])
        if (j + 1) % 512 == 0:
            print("Fejer latitudes", 2 * (j + 1), flush=True)
    deviation = sum((u - v).mag() for u, v in zip(poles, mass))
    print("Total mass error in units of 10^-15", -(-deviation * D // S))
    assert deviation * 10**12 < S
    return blocks


def positive(h):
    # Integer elimination. Round each Schur complement down in PSD order.
    for k, row in enumerate(h):
        a = row[k]
        assert a > 0, ("Nonpositive pivot", k)
        for i in range(k + 1, len(h)):
            s, x = h[i], h[i][k]
            for j in range(k + 1, i + 1):
                s[j] -= x * h[j][k] // a
            s[i] -= len(h) - k - 1


def spectral(blocks, a, weights, limit):
    # Check the norm on the image of the row sign cube by a diagonal bound.
    # Only entries on and below the diagonal are used.
    assert len(a) == ROWS and limit > 0
    mat = [[0] * DIM for row in a]
    for j, (l, m) in enumerate(BASIS):
        ds = DEGREES[abs(m)]
        b = blocks[abs(m)]
        q = ds.index(l)
        col = [(BASIS.index((k, m)), b[max(i, q)][min(i, q)]) for i, k in enumerate(ds)]
        for row, out in zip(a, mat):
            out[j] = sum(row[i] * v for i, v in col)
    scale = (limit * D) ** 2
    assert scale % 10**12 == 0
    h = []
    for i, v in enumerate(mat):
        t = [-sum(x * y for x, y in zip(row, v)) for row in a[: i + 1]]
        t[i] += weights[i] * (scale // 10**12)
        h.append(t)
    positive(h)
    print("PSD test passed at", limit, "units of 10^-24", flush=True)


def main():
    assert T % 10**9 == 0 and 2 * 91 * 16 * 4 * 10**15 < T
    hints = read("roots.json")
    coarse = gauss(hints[2:])
    mu = filter_moments(406, hints[0])
    tau = filter_moments(4086, hints[1])
    nu = {l: chi(l) * tau[l] * mu[l].inv() for l in ODD}
    print(
        "Multiplier intervals scaled by 10^12",
        [(v.below(10**12), v.above(10**12)) for v in nu.values()],
    )
    from axes import FLOORS

    assert [(v.below(10**12), v.above(10**12)) for v in nu.values()] == [
        (f, f + 1) for f in FLOORS
    ]
    assert nu[1].lo * 10**10 > 10000030680 * S
    assert all(S < v.lo <= v.hi < S * 1001 // 1000 for v in nu.values())
    a, weights = matrix()
    diag = [
        [[round1(nu[l] - ONE) ** 2 if l == j else 0 for l in ds] for j in ds]
        for ds in DEGREES
    ]
    spectral(diag, a, weights, 26 * (T // 10**6))
    blocks = gram(read("plan.json"), coarse, mu)
    digest = sha256(str(blocks).encode("ascii")).hexdigest()
    print("Rounded Gram blocks", digest)
    spectral(blocks, a, weights, 640 * (T // 10**9))
    print("Transfer and coarse comparison passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    main()
