"""A comparison using only a sharp integral inequality and finite sign words."""

from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
from subprocess import run

BASE = Path(__file__).resolve().parent
UNIT = 10**9


def series(data, n, Q):
    # A recurrence at rational cosines. All bounds are in units of 1/Q.
    agg = [0] * (n + 1)
    for y, v in zip(data["points"], data["weights"], strict=True):
        x = y * Q // 100000
        assert 0 < x < Q and 1000 * (x + 1) ** 2 < 999 * Q**2
        row = [Q, x]
        for j in range(1, n):
            row.append(((2 * j + 1) * x * row[-1] - j * Q * row[-2]) // ((j + 1) * Q))
        assert max(map(abs, row)) <= 2 * Q
        for j in range(1, n + 1, 2):
            agg[j] += row[j] * v
    size = sum(map(abs, data["weights"]))
    w = F(1)
    for j in range(1, n + 1, 2):
        if j > 1:
            w *= F(1 - j, j)
        assert abs(w) <= 1
        agg[j] = (w * agg[j]).__floor__()
    return agg, 1000 * (n + 1) * size + 2, (abs(w) * size * Q).__ceil__()


def recurrence(exe):
    from angular import entries, leg, shift, HERE, N, S

    data = json.loads((BASE / "singular.json").read_text())
    goal, additional = shift(json.loads((HERE / "polygons.json").read_text())["filter"])
    rows, den, pay = entries(data["co"])
    vals = run(
        [exe], input="\n".join(rows) + "\n", text=True, capture_output=True, check=True
    )
    maxima = list(map(int, vals.stdout.split()))
    s = sum(F(2, (2 * j + 1) * 3 ** (2 * j + 1)) for j in range(14))
    assert s + F(3, 3**29) < F(".693147181")
    cap = F(data["offset"], UNIT) + sum(
        F(t, r * UNIT) for t, r in zip(maxima, den, strict=True)
    )
    cap += F(".693147181") * sum(map(abs, data["weights"])) / UNIT + additional
    print("Singular comparison", float(cap), maxima, flush=True)
    assert cap < F(".72760")
    c, error, tail = series(data, N, S)
    for sgn, table in zip((1, -1), pay):
        rem = data["offset"] * S - tail
        data0 = [data["offset"] * S] * (N + 1)
        for x, t in table.items():
            a, q = leg(x)
            rem += t * S if not x else -abs(t) * q
            for j in range(1, N + 1, 2):
                data0[j] += a[j] * t - 100 * j * abs(t)
        gap = min(
            data0[j] + sgn * c[j] - error - goal[sgn].get(j, 0) * S * UNIT
            for j in range(1, N + 1, 2)
        )
        print(
            "Singular slack and tail",
            sgn,
            float(F(gap, S * UNIT)),
            float(F(rem, S * UNIT)),
            flush=True,
        )
        assert gap > 0 and rem > 0
    return cap


def laurent(exe, goal, additional):
    from cyclic import cc, S, SIZE, value

    text = json.loads((BASE / "singular.json").read_text())
    g = []
    # Complex-power cosine sequences computed by the Chebyshev recursion.
    big = [0] * (SIZE + 1)
    for v, t in zip(text["points"], text["weights"], strict=True):
        seq = [S, v * S // 100000]
        for j in range(2, SIZE + 1):
            seq.append(2 * v * seq[-1] // 100000 - seq[-2])
        big = [a + t * b for a, b in zip(big, seq, strict=True)]
    total = sum(abs(t) for t in text["weights"])
    values = [0] * (SIZE + 1)
    for j in range(1, SIZE + 1, 2):
        u = (j - 1) // 2
        op = F((-4) ** u, (2 * u + 1) * comb(2 * u, u))
        values[j] = (op * value(j, big)).__floor__()
    error = (SIZE + 2) ** 3 * 10 * total * S * S
    d = []
    for tag, row in text["co"].items():
        n = int(tag[1:])
        flag = dict(s=-1, d=1, b=0)[tag[0]]
        g.append(" ".join(map(str, [n, flag, *row])))
        d.append(n * (1 + (flag >= 0)))
    result = run(
        [exe], input="\n".join(g) + "\n", text=True, capture_output=True, check=True
    )
    val = list(map(int, result.stdout.split()))
    # Upper endpoint for log(2) from the power series at 1/2.
    log = sum(F(1, j * (1 << j)) for j in range(1, 41)) + F(1, 41 * (1 << 40))
    cap = (
        text["offset"] + sum(F(k, h) for k, h in zip(val, d, strict=True)) + log * total
    ) / UNIT + additional
    print("Other singular comparison", float(cap), flush=True)
    assert cap < F(".72760")
    for sgn in [1, -1]:
        poly = [S * text["offset"]] * (SIZE + 1)
        tail = S * text["offset"] - (S * total * abs(op)).__ceil__()
        envelope = text["offset"]
        for name, row in text["co"].items():
            n = int(name[1:])
            m = (n - 1) // 2
            for i, t in enumerate(row):
                if t == 0:
                    continue
                if i < m:
                    a, b = i + 1, n
                else:
                    a, b = 2 * (i - m) + (name[0] == "d"), 2 * n
                    t *= sgn
                r = [cc(a * j % (2 * b), b) for j in range(SIZE + 1)]
                poly = [x + t * y for x, y in zip(poly, r, strict=True)]
                envelope += abs(t)
                if a == 0:
                    tail += S * t
                else:
                    from math import isqrt

                    x = F(r[1], S)
                    z0 = F(value(SIZE - 1, r), S**3)
                    z1 = F(value(SIZE, r), S**3)
                    v = z0 * z0 + z1 * z1 - 2 * x * z0 * z1 + F(1, 10**18)
                    q = 1 - (x + F(1000, S)) ** 2
                    assert q > 0 and v > 0 and abs(z0) < 2 and abs(z1) < 2
                    tail -= abs(t) * (1 + isqrt(int(v * S * S / q)))
        assert tail > 0
        for j in range(1, SIZE + 1, 2):
            z = (
                value(j, poly)
                + sgn * values[j]
                - error
                - 2000 * (j + 1) * envelope * S * S
            )
            assert z > goal[sgn].get(j, 0) * UNIT * S**3
    return cap


if __name__ == "__main__":
    recurrence(Path.cwd() / "words")
