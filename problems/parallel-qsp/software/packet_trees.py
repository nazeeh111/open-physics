"""Integer cover for every pair of upper-half-plane roots ordered by radius."""

import itertools
import json
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
from math import factorial, isqrt, prod
from pathlib import Path

A = 102400
P = 2**44
B = P * P
STEP = 1
RAD = 4


def get_nodes():
    data = json.loads(
        (Path(__file__).resolve().parents[1] / "packets" / "nodes.json").read_text()
    )
    if len(data) != 6:
        raise ValueError("node groups")
    for i, block in enumerate(data):
        for run in block:
            if (
                len(run) != i + 1
                or len(set(run)) != i + 1
                or any(type(t) is not int or t < 0 or t > 1000 for t in run)
            ):
                raise ValueError("interpolation nodes")
    return dict(enumerate(data))


NODES = get_nodes()


def up(a, b):
    return -(-a // b)


@lru_cache(None)
def exp_pair(i):
    t = F(i, 100)
    h = sum(t**k / factorial(k) for k in range(61))
    return h, h + t**61 / factorial(61) / (1 - t / 62)


def e(i):
    q = 1 / exp_pair(i)[0]
    return up(q.numerator * P, q.denominator)


def dual(xs):
    out = []
    for i in xs:
        y = exp_pair(i)[1] / prod(F(abs(i - j), 100) for j in xs if i != j)
        out.append((i, up(y.numerator * P, y.denominator)))
    return out


probes = {m: [dual(x) for x in l] for m, l in NODES.items()}
knots = sorted({i for l in NODES.values() for x in l for i in x})
cuts = list(range(0, 801, STEP))
wt = [e(i) for i in cuts[:-1]]
low = {
    i: int(P / exp_pair(i)[1])
    for i in [
        0,
        10,
        25,
        40,
        50,
        75,
        100,
        125,
        150,
        175,
        200,
        230,
        275,
        300,
        330,
        360,
        420,
        475,
        525,
    ]
}


def bound(di, m):
    z = 0
    for atoms in probes[m]:
        if any(di[i] == 0 for i, a in atoms):
            continue
        k = sum(up(a * P, di[i]) for i, a in atoms)
        z = max(z, B // k)
    return z


v0 = {m: bound(dict.fromkeys(knots, P), m) for m in NODES}


@lru_cache(8192)
def profile(r, s, c, d):
    # Distances from t to a root of modulus in [r,s]/A and cosine in [c,d]/A
    small = {}
    for i in sorted(set(knots) | set(low)):
        t = i * (A // 100)
        h = max(0, r - t, t - s)
        b = h * h * A + 2 * t * r * (A - d)
        small[i] = isqrt(b * B // (A**3))
    high = []
    for i in cuts:
        t = i * (A // 100)
        high.append(
            up(
                P
                * (
                    t * t * A
                    + max(r * r * A - 2 * r * t * c, s * s * A - 2 * s * t * c)
                ),
                A**3,
            )
        )
    top = [max(t, u) for t, u in itertools.pairwise(high)]
    U = max(w * a for w, a in zip(wt, top))
    vals = {m: bound(small, m) for m in NODES if 1 <= m <= 4}
    return small, top, up(U, P), vals


def good(n, z):
    r, s, c, d, *other = z
    if other:
        y, Y, g, h = other
        if r > Y:
            return 0
        s = min(s, Y)
        y = max(y, r)
    lo, t, U, V = profile(r, s, c, d)
    v = max(V[n - 1], v0[n], P * r**n // A**n)
    if not other:
        limit = {2: 230, 3: 217, 4: 200}[n]
        if U * 100 <= v * limit:
            return 1
        if r:
            radius = up(U * 100 * A**n, P * limit * r ** (n - 1))
            if any(
                f * lo[i] * (i * (A // 100) - radius) ** (n - 1) * limit
                >= U * 100 * P * A ** (n - 1)
                for i, f in low.items()
                if i * (A // 100) > radius
            ):
                return 2
        return None
    lo2, t2, U2, V2 = profile(y, Y, g, h)
    v = max(v, V2[n - 1], P * r * y ** (n - 1) // A**n)
    v = max(
        v,
        max(
            (
                f * lo[i] * (y - i * (A // 100)) ** (n - 1) // (P * A ** (n - 1))
                for i, f in low.items()
                if i * A // 100 <= y
            ),
            default=0,
        ),
    )
    U = min(U, U2)
    U12 = up(max(w * a * b for w, a, b in zip(wt, t, t2)), B)

    def fits():
        return U12 <= v * 5 or (n == 4 and 3 * U * U12 <= 50 * v * v)

    if fits():
        return 2
    v = max(v, bound({i: lo[i] * lo2[i] // P for i in knots}, n - 2))
    return 3 if fits() else None


def split(z):
    n = len(z)
    cost = [
        (z[i + 1] - z[i]) * (2 if (i % 4) == 0 else 1 + z[i - 2] // A)
        for i in range(0, n, 2)
    ]
    j = 2 * cost.index(max(cost))
    v = (z[j] + z[j + 1]) // 2
    if v <= z[j] or v >= z[j + 1]:
        raise ArithmeticError(z)
    return j // 2, z[: j + 1] + (v,) + z[j + 2 :], z[:j] + (v,) + z[j + 1 :]


def solve(n, sz):
    flags = []
    stats = [0] * 4
    mx = 0

    def visit(z, depth):
        nonlocal mx
        mx = max(mx, depth)
        v = good(n, z)
        if v is not None:
            stats[v] += 1
            flags.append(".")
            return
        if depth >= 54:
            raise ValueError((n, [x / A for x in z]))
        j, x, y = split(z)
        flags.append(str(j))
        if len(flags) > 2000000:
            raise ValueError("too many nodes")
        for k in (x, y):
            visit(k, depth + 1)

    visit((0, RAD * A, -A, A) * sz, 0)
    return "".join(flags), stats, mx


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--write", action="store_true")
    a = parser.parse_args()
    if a.write:
        a.folder.mkdir(exist_ok=True, parents=True)
    for n, k in [(2, 1), (3, 1), (4, 1), (4, 2), (5, 2)]:
        text, counts, depth = solve(n, k)
        dest = a.folder / f"tree-{n}-{k}.txt"
        if a.write and not dest.exists():
            dest.write_text(text + "\n")
        if dest.read_bytes() != (text + "\n").encode():
            raise ValueError(f"tree mismatch {dest}")
        print(n, k, sum(counts), "leaves, depth", depth, flush=True)


if __name__ == "__main__":
    main()
