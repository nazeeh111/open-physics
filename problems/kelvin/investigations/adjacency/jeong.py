"""Recreate the eight-cell witness from a two-layer torus bundle.

No data file is needed. Pass Challenge.lean and A15Bridge.lean as two optional
paths for entry-by-entry comparison at the source revision named in README.md.
"""
from collections import Counter
import hashlib
from pathlib import Path
import re
import sys

from barrels import H, L, N, V, motion, minus, neg, upper_to_lower


# For each cell, give the layer, two lattice coordinates modulo two and
# the offset and sense taking the source ring to the layer frame.
CELLS = ((0, 0, 0, 2, -1), (0, 1, 0, 3, 1), (1, 1, 0, 10, 1), (0, 1, 1, 7, 1),
         (1, 1, 1, 2, 1), (1, 0, 1, 3, -1), (0, 0, 1, 1, 1), (1, 0, 0, 11, -1))
INDEX = {row[:3]: i for i, row in enumerate(CELLS)}
assert len(INDEX) == 8
CHART = [motion(*row[3:]) for row in CELLS]


def neighbor(cell, slot):
    """Coordinates in each layer use that layer's own basis."""
    i, x, y = CELLS[cell][:3]
    u, v = L[slot]
    if H[slot] == 0:
        x, y = x + u//2, y + v//2
    elif H[slot] == 1:
        x, y = x + (u-1)//2, y + (v-1)//2
        x, y = y - x + i, x + i       # inverse Fibonacci step and seam offset
        i = 1 - i
    else:
        x, y = x - (1-i), y - (1-i)
        x, y = y, x + y
        u, v = upper_to_lower(1, (u, v))
        x, y = x + (u+1)//2, y + (v+1)//2
        i = 1 - i
    return INDEX[i, x % 2, y % 2]


def face_order():
    """Read off the oriented face cycles from the two rings of pentagons."""
    yield 12, tuple(range(0, 12, 2))
    for i in range(0, 12, 2):
        yield i, (12, (i-2) % 12, (i-1) % 12, i+1, (i+2) % 12)
    for i in range(1, 12, 2):
        yield i, (i-1, (i-2) % 12, 13, (i+2) % 12, (i+1) % 12)
    yield 13, (1, 11, 9, 7, 5, 3)


def tables():
    order = dict(face_order())
    assert all(set(order[i]) == N[i] for i in V)
    darts = [(i, j) for i in order for j in order[i]]
    assert len(darts) == len(set(darts)) == 72
    nxt, tau, deg = [], [], []
    for i, j in darts:
        seq = order[i]
        nxt.append(darts.index((i, seq[(seq.index(j) + 1) % len(seq)])))
        tau.append(darts.index((j, i)))
        deg.append(len(seq))

    def project(cell, slot, step):
        p = L[CHART[cell][slot]]
        return upper_to_lower(1, p) if step == 1 else p

    def cross(cell, a, b):
        i, j = CHART[cell][a], CHART[cell][b]
        other = neighbor(cell, i)
        k = H[i]
        r, s = project(cell, a, -k), project(cell, b, -k)
        (A,) = [t for t in V if H[CHART[other][t]] == -k and
                project(other, t, k) == neg(r)]
        (B,) = [t for t in N[A] if H[CHART[other][t]] == H[j] - k and
                project(other, t, k) == minus(s, r)]
        assert neighbor(other, CHART[other][A]) == cell
        assert neighbor(other, CHART[other][B]) == neighbor(cell, j)
        return 72*other + darts.index((A, B))

    sigma = [cross(c, i, j) for c in range(8) for i, j in darts]
    for c in range(8):
        assert Counter(neighbor(c, i) for i in V) == {b: 2 for b in range(8) if b != c}
    for k, p in enumerate(sigma):
        assert sigma[p] == k and deg[k % 72] == deg[p % 72]
        assert sigma[72*(p//72) + nxt[p % 72]]//72 == k//72
        assert sigma[72*(k//72) + nxt[k % 72]] == 72*(p//72) + nxt.index(p % 72)
        r = k
        for _ in range(3):
            r = 72*(sigma[r]//72) + tau[sigma[r] % 72]
        assert r == k
    return dict(z14Next=nxt, z14Tau=tau, z14Deg=deg, sigma=sigma)


DIGESTS = {
    "z14Next": "751d407ae2125104040249e164b9ee5f341ac809e3dc47579abc45ccff2e979d",
    "z14Tau": "84348c2de235578c683151dee4d6e6276bb702a4fb0357d84d5bc22d47d82c96",
    "z14Deg": "09e566ee0fe53c55e4fc69d1fb2b5f85c4cfb61c4d6a73d15b0e07ea4111fb23",
    "sigma": "088d6f0a6d7ce687d426a5a1e79ec5e90909ebf090d152fbc23236cd34ba4229",
}


def extract(challenge, bridge):
    rows = {}
    for name in ("z14Next", "z14Tau", "z14Deg"):
        body = re.search(r"def " + name + r"\s*:\s*Array Nat := #\[([^\]]*)\]", challenge)
        rows[name] = [int(s) for s in body.group(1).split(",")]
    line = next(s for s in bridge.splitlines() if s.startswith("private def lobell8Tree "))
    rows["sigma"] = [int(s) for s in re.findall(r"\.leaf (\d+)", line)]
    return rows


if __name__ == "__main__":
    if len(sys.argv) not in (1, 3):
        raise SystemExit("python3 -B jeong.py [Challenge.lean A15Bridge.lean]")
    computed = tables()
    for name, data in computed.items():
        assert hashlib.sha256(",".join(map(str, data)).encode()).hexdigest() == DIGESTS[name]
    print("Eight-cell bundle recovered all three 72-entry arrays and the 576-entry gluing digest")
    if len(sys.argv) == 3:
        assert computed == extract(*(Path(p).read_text() for p in sys.argv[1:]))
        print("All 792 entries agree with the supplied Lean sources")
