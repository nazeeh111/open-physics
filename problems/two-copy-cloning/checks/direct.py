#!/usr/bin/env python3
"""Cross-check the pinned original accepted-vector certificate.

The C++ code expands the full physical rows using explicit Pauli phases.
The Python part uses finite rotations through pi/4. Only the last comparison
reuses the primary checker's elimination order. Run with Python 3.10+ and
Clang++ with signed 128-bit integer support. No optimization package needed.
"""

import gzip
import json
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import permutations, product
from pathlib import Path
from runpy import run_path
from subprocess import run
from tempfile import TemporaryDirectory


def rowscale(a, i):
    if i == 0:
        return 1
    if i == 1:
        return [0, 2, -1, -1][a[1]]
    if i == 2:
        return [0, 0, 1, -1][a.index(1)]
    return 1 if a[2] == a[1] % 3 + 1 else -1


def expanded(c, fn):
    axes = [(0,) + p for p in permutations(range(1, 4))]
    with open(fn, "w") as f:
        print(len(c["labels"]), c["scale"], file=f)
        for x, y, u, v in c["labels"]:
            print(x, y, len(u), len(v), *u, *v, file=f)
        print(len(c["squares"]), file=f)
        for desc, mat in c["squares"]:
            d = defaultdict(lambda: [0] * len(mat[0]))
            assert max(abs(a) for row in mat for a in row) * 36 * 4 * len(mat) < 2**62
            for r, ((x, A, B), i, j) in enumerate(desc):
                for p, q in product(axes, repeat=2):
                    k = rowscale(p, i) * rowscale(q, j)
                    if not k:
                        continue

                    def move(w):
                        return tuple((u & 48) + 4 * p[u // 4 % 4] + q[u % 4] for u in w)

                    row = d[x, move(A), move(B)]
                    for column, v in enumerate(mat[r]):
                        row[column] += k * v
            print(len(d), len(mat[0]), file=f)
            for (x, a, b), v in d.items():
                print(x, len(a), len(b), *a, *b, *v, file=f)


def unpack(k):
    return (k[0], k[1], tuple(k[2]), tuple(k[3]))


def e1(i, j):
    return (
        int(i == 2) + int(j == 2) - int((i ^ j) == 2) + 2 * int(i >= 2 and j in (1, 2))
    )


def rphase(w):
    h, p = 0, 0
    for k in w:
        v = k % 16
        h -= e1(p // 4, v // 4) + e1(p % 4, v % 4)
        p ^= v
    return h, p


def key(x, y, a, b):
    # raw moment to dressed label
    trans = [0, 2, 1, 3]
    opts = []
    for pl, cp, ad in product(range(2), repeat=3):
        i, j = x, y
        A, B = a, b
        if pl:
            i, j = 3 - i, 3 - j
            A, B = [tuple(t ^ 48 for t in w) for w in (b, a)]
        if cp:
            i, j = trans[i], trans[j]
            A, B = [
                tuple(16 * trans[t // 16] + (t // 4 % 4) + (t % 4) * 4 for t in w)
                for w in (A, B)
            ]
        if ad:
            i, j = j, i
            A, B = A[::-1], B[::-1]
        h, _ = rphase(A + B)
        if ad:
            h = -h
        left = [0]
        right = [0]

        def move(w):
            z = []
            for t in w:
                p, q = divmod(t % 16, 4)
                if p not in left:
                    left.append(p)
                if q not in right:
                    right.append(q)
                z.append(t // 16 * 16 + left.index(p) * 4 + right.index(q))
            return tuple(z)

        opts.append(((i, j, move(A), move(B)), h % 4))
    k, h = min(opts)
    if (k, (h + 2) % 4) in opts:
        return k, None
    return k, h


def rotations(k):
    # A finite rotation through pi/4, instead of differentiating.
    x, y, a, b = k
    h, r = rphase(a + b)
    for u in [4, 1]:
        for p, q in [(1, 2), (2, 3), (3, 1)]:
            w = [r, *a, *b]
            js = [l for l, v in enumerate(w) if (v // u) % 4 in (p, q)]
            assert len(js) % 2 == 0
            if len(js) < 4:
                continue
            row = defaultdict(int)
            row[k] += 2 ** (len(js) // 2)
            for mask in range(2 ** len(js)):
                if mask.bit_count() % 2:
                    continue
                v = w.copy()
                z = 1
                for m, j in enumerate(js):
                    if (mask >> m) & 1:
                        if (v[j] // u) % 4 == q:
                            z = -z
                        v[j] ^= u * (p ^ q)
                t = tuple(v[1:])
                assert rphase(t)[1] == v[0]
                label, ph = key(x, y, t[: len(a)], t[len(a) :])
                if ph is None:
                    continue
                assert (h - ph) % 2 == 0
                row[label] -= z * (1 if (h - ph) % 4 == 0 else -1)
            yield {l: v for l, v in row.items() if v}


def finish(c, lines):
    tags = list(map(unpack, c["labels"]))
    pos = {t: i for i, t in enumerate(tags)}
    el = {}
    for k in tags:
        for rel in rotations(k):
            if any(l not in pos for l in rel):
                continue
            row = {pos[l]: Fraction(v) for l, v in rel.items()}
            while row:
                r = max(row)
                v = row.pop(r)
                if r not in el:
                    el[r] = {i: -u / v for i, u in row.items()}
                    break
                for i, u in el[r].items():
                    row[i] = row.get(i, 0) + v * u
                    if not row[i]:
                        del row[i]
    print("pi/4 rank", len(el))
    z = [int(v) for v in lines]
    assert len(z) == len(pos)
    for k in sorted(el, reverse=True):
        for j, u in el[k].items():
            z[j] += u * z[k]
        z[k] = 0
    a, b = [z[pos[i, i, (), ()]] for i in [0, 1]]
    rem = sum(map(abs, z)) - abs(a) - abs(b)
    print("direct certificate", a, b, rem)
    M = Fraction(max(a, b) + rem, 8 * c["scale"] ** 2)
    print(M, float(M))
    assert M == Fraction(1438267801449409770401366627, 2500000000000000000000000000)


def main():
    if not __debug__:
        raise SystemExit("Run without -O")
    here = Path(__file__).resolve().parent
    folder = here.parent / "certificate"
    binary = (folder / "accepted.json.gz").read_bytes()
    assert (
        sha256(binary).hexdigest()
        == "f10585e6fd548ffb374625bf80c8138c419dae985ebf8f4c39f291751b84682d"
    )
    c = json.loads(gzip.decompress(binary))
    with TemporaryDirectory(dir=here, ignore_cleanup_errors=True) as temp:
        data = Path(temp) / "rows"
        executable = Path(temp) / "direct"
        run(
            [
                "clang++",
                "-std=c++17",
                "-ftrapv",
                "-O3",
                str(here / "independent.cpp"),
                "-o",
                str(executable),
            ],
            check=True,
        )
        expanded(c, data)
        with data.open("r") as fp:
            raw = run([str(executable)], stdin=fp, stdout=-1, check=True).stdout
    assert (
        sha256(raw).hexdigest()
        == "309afc34d38ead1e01bf959d32676a5565a3ab3e2cee68cdee1ce1a3c5fe192b"
    )
    print("All direct integer coefficients match the reference digest")
    lines = raw.splitlines()
    finish(c, lines)
    # Use the very same raw integers with the paper's elimination order.
    primary = run_path(str(folder / "verify.py"))
    tags = list(map(unpack, c["labels"]))
    out = Counter(dict(zip(tags, map(int, lines), strict=True)))
    assert primary["eliminate"](out, tags) == 1355
    a, b = (out.pop((i, i, (), ())) for i in range(2))
    rem = sum(map(abs, out.values()))
    assert (a, b, rem) == (
        46024515712934785225154888576,
        46024515665220009248408885440,
        53646195035204206613216,
    )
    bound = Fraction(max(a, b) + rem, 8 * c["scale"] ** 2)
    print("Direct coefficients and paper elimination", bound)
    assert bound == Fraction(1438267792472806888417546931, 2500000000000000000000000000)


if __name__ == "__main__":
    main()
