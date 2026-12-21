"""Sign certificates. Solve the rational 11 by 11 systems by integer elimination."""

from pathlib import Path
from fractions import Fraction as F
import json
from payoff import require, dotted, DEG, BLOCKS, D, WEIGHT, N, SCALE, UNIT
from rank import targets

ROOT = Path(__file__).resolve().parent
BEST = 17950847275605121507560570


def scores(file, count):
    words = iter(file.read_text().splitlines())
    a = [[int(v) for v in next(words).split()] for _ in range(count)]
    out = []
    for row in a:
        r = list(map(int, next(words).split()))
        require(len(row) == len(r) == D)
        val = [0] * 11
        for side, x, y in zip(BLOCKS, row, r, strict=True):
            val[side] += x * y
        out.append(val)
    require(next(words, None) is None)
    require(dotted(out[0], WEIGHT) == BEST)
    return out


def solve(a, b):
    mat = [row + [v] for row, v in zip(a, b, strict=True)]
    den = 1
    for j in range(11):
        row = next(i for i in range(j, 11) if mat[i][j])
        mat[j], mat[row] = mat[row], mat[j]
        p = mat[j][j]
        for i in range(j + 1, 11):
            t = mat[i][j]
            for k in range(j + 1, 12):
                x = p * mat[i][k] - t * mat[j][k]
                require(x % den == 0)
                mat[i][k] = x // den
        den = p
    v = [F() for _ in range(11)]
    for i in reversed(range(11)):
        v[i] = (
            (mat[i][11] - dotted(mat[i][i + 1 : 11], v[i + 1 :])) / mat[i][i]
            if i < 10
            else F(mat[i][11], mat[i][i])
        )
    require(all(dotted(z, v) == t for z, t in zip(a, b, strict=True)))
    return sum(map(abs, v))


def audit(file, ns):
    A = scores(file, ns)
    indices = json.loads((ROOT / "bases.json").read_text())
    used = {0}

    def test(ix, j, b, t=0, h=0, den=1):
        require(len(set(ix)) == len(ix) == 11 and min(ix) >= 0 and max(ix) < ns)
        used.update(ix)
        a = [[A[i][k] for i in ix] for k in range(11)]
        rhs = [0] * 11
        rhs[j] = b * SCALE
        rhs[t] += h * SCALE
        return solve(a, rhs) / den

    l1 = test(indices["main"], 0, 1)
    leading = F(".999999880") * l1
    require(F("1.44510356379") < l1 < F("1.44510356381"))
    require(leading < F("1.4451034"))
    cap = F(".999999876") * UNIT / BEST
    require(cap < F("1.445097841"))
    print("Best sign", BEST, "unrestricted fixed bound", float(cap))
    print("First coordinate norm", float(l1), "ratio bound", float(leading))
    candidate = F(173, 250) * F(".999999880")
    results = {}
    for j, s, q, ix in indices["ranges"]:
        require(1 <= j <= 10 and abs(s) == 1 and 0 < q <= 2**29)
        b = test(ix, 0, 2**29, j, s * q, 2**29)
        r = (candidate * b - 1) * 2**29 / q
        results[j, s] = s * r
    require(len(results) == 20)
    for j in range(1, 11):
        lo = (results[j, -1] * 10**8).__floor__()
        hi = (results[j, 1] * 10**8).__ceil__()
        print("Necessary open interval x 10^8", DEG[j], lo, hi)
    target = set(targets())
    slopes = {(j, s) for j in range(1, 11) for s in (-1, 1)}
    high = far = F(0)
    for tag, i, j, s, q, ix in indices["families"]:
        if tag == "high":
            target.remove((i, j, s, q))
            l = test(ix, i, 10000 - q, j, s * q, 10000)
            high = max(high, l)
        else:
            require(tag == "far" and i == 0 and q > 0)
            slopes.remove((j, s))
            z = test(ix, 0, 100, j, s * q, 100)
            c = min(1 + F(9 * q, 1000), F(10, 11) + F(q, 100))
            far = max(far, z / c)
    require(not target and not slopes and len(used) == ns)
    require(high < 1 / F(".692746") and far < 1 / F(".69757"))
    require(max(high, far) < 1 / F(".69272"))
    require((1 + F(".000241") / F(".9336")) / F(".69272") < F("1.44396"))
    print(
        "Worst guarantees, higher leaders and transition",
        float(1 / high),
        float(1 / far),
        "rows used",
        len(used),
    )


if __name__ == "__main__":
    audit(Path("signed"), (ROOT / "signs.bin").stat().st_size // (N // 4))
