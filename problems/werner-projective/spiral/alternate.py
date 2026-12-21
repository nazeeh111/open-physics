"""Second calculation with a scalar harmonic recurrence and column Gram products."""

import json
from fractions import Fraction as R
from math import isqrt
from pathlib import Path
from hashlib import sha256

BASE = Path(__file__).resolve().parent
LEVELS = [1, 3, 5, 7, 9, 11, 13, 15, 17, 21, 25]
DIMS = [2 * i + 1 for i in LEVELS]
B = 32768
N = 49152
PER = (N * B) ** 2
PAY = [
    10000000,
    -6795963,
    4889024,
    -2512732,
    828163,
    -66385,
    -94595,
    47987,
    -17282,
    -13519,
    -1155,
]
SUM = PER * 10**7
RECORD = 17950847275605121507560570


def check(x, why="verification"):
    if not x:
        raise ArithmeticError(why)


def upper(x, n=68):
    x = R(x)
    return R(1 + isqrt((x.numerator << (2 * n)) // x.denominator), 1 << n)


def vector_data():
    # Each error is in units of the last place at precision 116.
    tot = [R() for _ in range(71)]
    for m in range(71):
        prev = 0
        e = 16 * m
        for j in range(m, 71):
            if j > m:
                a = upper(R((2 * j - 1) ** 2, j * j - m * m), 24)
                b = upper(R((j - 1) ** 2 - m * m, j * j - m * m), 24)
                prev, e = e, 1 + int(a * (e + 3) + b * prev + 6)
            if not j:
                continue
            w = upper((2 * j + 1) * (2 if m else 1), 24)
            y = (w * e + 3) / (1 << 116) + R(1, 1 << 41)
            tot[j] += y * y * (1 + (m != 0))
    return [upper(t) for t in tot]


def inputs(work):
    hashes = [
        "709093eaef839cba1f74b23f045e36bac36cdaeaddede69918fc406f3f85983b",
        "a24827cdd6e1fe27cfc0f3f0d8a230fc5cd9938f51cd63773a8c89d22631b93d",
    ]
    for path, h in zip(("xalt", "yalt"), hashes, strict=True):
        check(sha256((work / path).read_bytes()).hexdigest() == h)
    err = vector_data()
    out = iter(
        list(map(int, row.split()))
        for row in (work / "reverse.out").read_text().splitlines()
    )
    l2 = R(0)
    proj = R(0)
    allowances = {12: 8, 20: 15, 28: 25, 36: 45, 44: 70, 52: 95, 60: 130, 70: 110}
    for j in range(2, 71, 2):
        c = next(out)
        check(len(c) == 2 * j + 1)
        high = upper(sum(v * v for v in c)) / (1 << 41) + N * err[j]
        l2 += (high / N) ** 2
        proj += (high / (j * (j + 1))) ** 2
        if j in allowances:
            check(l2 <= R(allowances[j], 10**6) ** 2, ("moment", j, float(upper(l2))))
        if j == 50:
            check(proj <= R(362, 100000) ** 2)
        if j == 60:
            check(proj <= R(390, 100000) ** 2)
    print(
        "Other moment and potential bounds",
        float(upper(l2)),
        float(upper(proj)),
        flush=True,
    )
    full = small = tail = R(0)
    for j, c in zip(LEVELS, PAY, strict=True):
        t = next(out)
        check(len(t) == 2 and min(t) >= 0)
        e = upper(R(max(t), N)) / (1 << 41) + err[j]
        full += e * e
        if j == 1:
            check(e <= R(16, 10**6))
        if j <= 15:
            check(e <= R(52, 10**6))
            small += e * e
        if j > 11:
            tail += (e * c / 10**7) ** 2
    check(full <= R(750, 10**6) ** 2 and small <= R(105, 10**6) ** 2)
    x = [next(out) for _ in range(265)]
    y = [next(out) for _ in range(265)]
    check(next(out, None) is None)
    v = score = delta = 0
    q = [a for a, width in zip(PAY, DIMS, strict=True) for _ in range(width)]
    for c, a, b in zip(q, x, y, strict=True):
        check(len(a) == len(b) == 7)
        for h in range(3):
            v += c * a[h] * b[h]
            score += c * a[h + 3] * b[h + 3]
            delta += abs(c) * (
                2 * abs(a[h + 3]) * b[6] + 2 * abs(b[h + 3]) * a[6] + 4 * a[6] * b[6]
            )
    printed = R(v, 10**14)
    check(printed == R(81064770916460246414758987052063494053, 3125000000000))
    check(printed > R("0.99999972397") * SUM)
    lo, hi = R(score - delta, 1 << 96), R(score + delta, 1 << 96)
    check(25940730591867787400453026 < lo <= hi < 25940730591872211090376772)
    check(lo > R("0.999999874") * SUM and hi < R("0.999999875") * SUM)
    print("Other unit enclosure", float(lo / SUM), float(hi / SUM), flush=True)
    return upper(tail), err


def grams(work, tail, err):
    out = iter(
        list(map(int, line.split()))
        for line in (work / "audit.out").read_text().splitlines()
    )
    caps = [R(0), R(0)]
    for i in (0, 1):
        a, b, h = next(out)
        check(min(a, b) > 0 and h <= B * B * R(174, 100) ** 2)
        vals = [next(out) for _ in range(3)]
        check(all(len(o) == 265 for o in vals))
        unit = N * B**2
        tr = sum(vals[j][j] for j in range(3))
        check(
            sum(
                (3 * vals[j][k] - (j == k) * tr) ** 2
                for j in range(3)
                for k in range(3)
            )
            <= (3 * unit * R(1, 2 * 10**6)) ** 2
        )
        check(tr > unit * R("2.99997"))
        # Same weight inequalities with coarser rational constants.
        cross = upper(sum(y * y for row in vals for y in row[3:])) / unit
        check(cross <= R("0.000021"))
        m = R(tr, 3 * unit)
        for j, t in enumerate((R(9, 10), R(68, 100))):
            p = R("1.000000000001")
            e = R("0.0000013")
            link = cross + e * R("1.001")
            rest = R("1.00024") / (1 - e)
            caps[j] += p * (m + R("0.0000000003") + t * link**2 / (m - t * rest)) / 2
        H = [next(out) for _ in range(78)]
        c = [abs(y) for y, w in zip(PAY, DIMS, strict=True) for _ in range(w)][:78]
        upper_rows = max(
            sum(abs(entry) * c[k] * c[j] for j, entry in enumerate(row))
            for k, row in enumerate(H)
        )
        u = upper(R(upper_rows, N * 10**14)) / (1 << 31)
        e = upper(sum((err[l] + upper(2 * l + 1) / (1 << 32)) ** 2 for l in LEVELS[:6]))
        check((u + e) ** 2 + tail**2 <= (R(458, 1000 * N)) ** 2)
    check(caps[0] <= R("0.999999880") and caps[1] <= R("0.999999876"))
    for i in range(2):
        low, v = next(out)
        check(low == (59026164234330758, 11174118902330334)[i] and v == RECORD)
        print("Other minimum signed field", i, low, flush=True)
    print("Other all-dimension caps", *[float(v) for v in caps], flush=True)
    return list(out)


def weights(A, rhs, I):
    # Each working row stores an integer signature and its representation
    # on the original basis. Apply the same elimination to the right side.
    check(len(set(I)) == len(I) == 11)
    mat = [A[t][:] + [int(i == j) for j in range(11)] for i, t in enumerate(I)]
    for j in range(11):
        b = max(range(j, 11), key=lambda u: abs(mat[u][j]))
        mat[b], mat[j] = mat[j], mat[b]
        p = mat[j][j]
        check(p)
        mat[j] = [R(x, p) for x in mat[j]]
        for i in range(11):
            if i != j and mat[i][j]:
                c = mat[i][j]
                mat[i] = [x - c * y for x, y in zip(mat[i], mat[j], strict=True)]
    w = [
        PER * sum(h * row[k] for h, row in zip(rhs, mat, strict=True))
        for k in range(11, 22)
    ]
    for t in range(11):
        check(sum(y * A[j][t] for y, j in zip(w, I, strict=True)) == PER * rhs[t])
    return sum(abs(x) for x in w)


def signs(A, work):
    check(len(A) * 2 * N == 8 * (work / "signs").stat().st_size)
    check(sum(a * b for a, b in zip(PAY, A[0], strict=True)) == RECORD)
    check(R(999999876, 10**9) * SUM / RECORD < R("1.445097841"))
    spec = json.loads((BASE / "bases.json").read_bytes())
    e = [[int(i == j) for j in range(11)] for i in range(11)]
    x = weights(A, e[0], spec["main"])
    check(R("1.44510356379") < x < R("1.44510356381"))
    check(x * R(999999880, 10**9) < R("1.4451034"))
    order = set()
    for j, s, d, I in spec["ranges"]:
        order.add((j, s))
        y = e[0][:]
        y[j] = s * R(d, 2**29)
        limit = R(999999880, 10**9) * R(173, 250)
        v = (limit * weights(A, y, I) - 1) / y[j]
        print(
            "Other endpoint",
            LEVELS[j],
            s,
            ((v * 10**8).__ceil__() if s == 1 else (v * 10**8).__floor__()),
            flush=True,
        )
    check(order == {(j, s) for j in range(1, 11) for s in [-1, 1]})
    law = {
        3: (332, 1144),
        5: (322, 1111),
        7: (261, 913),
        9: (225, 793),
        11: (190, 677),
        13: (164, 586),
        15: (141, 508),
    }
    seen = set()
    for key, i, j, s, d, I in spec["families"]:
        check(0 <= j < 11 and 0 <= i < 11)
        test = (key, i, j, s)
        check(test not in seen)
        seen.add(test)
        if key == "far":
            check(i == 0 and d > 0)
            u = e[0][:]
            u[j] = R(d * s, 100)
            cap = weights(A, u, I)
            check(
                R(69272, 100000) * cap < min(1 + R(9 * d, 1000), R(10, 11) + R(d, 100))
            )
        else:
            if LEVELS[i] in law:
                a, b = law[LEVELS[i]]
                check(
                    d == (a if s == 0 or (s == 1 and LEVELS[j] <= 3 * LEVELS[i]) else b)
                )
            else:
                check(d == 0)
            u = [
                R(f * (10000 - d) + s * d * g, 10000)
                for f, g in zip(e[i], e[j], strict=True)
            ]
            check(weights(A, u, I) * 69272 < 100000)
    needed = set()
    for i in range(8):
        for j in range(11):
            if i != j:
                for s in [-1, 1]:
                    needed.add(("high" if i else "far", i, j, s))
    for i in range(3, 11):
        needed.add(("high", i, i, 0))
    check(needed == seen)
    check((1 + R(1201, 10**7)) ** 2 < 1 + R(241, 10**6))
    check((1 + R(241, 933600)) / R("0.69272") < R("1.44396"))
    print("Other rational bases verified", len(seen) + 21, flush=True)


if __name__ == "__main__":
    work = Path(".")
    t, e = inputs(work)
    signs(grams(work, t, e), work)
