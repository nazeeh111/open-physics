#!/usr/bin/env python3
"""Direct physical expansion of the pinned variational certificate.

This implementation uses explicit Pauli phases, all group elements,
polarization of the variation terms, and finite pi/4 rotations. The last
comparison also uses the original elimination rule on the independent
integer ledger. Run with Python 3.10+ and Clang++ on a 64-bit system.
"""

import argparse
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

        def move(w, left=left, right=right):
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


def python_rows(tags, pos, indices):
    for i in indices:
        for rel in rotations(tags[i]):
            if rel and all(l in pos for l in rel):
                yield i, {pos[l]: v for l, v in rel.items()}


def finite_rows(tags, pos, use_python):
    if use_python:
        yield from python_rows(tags, pos, range(len(tags)))
        return
    # The C++ program is a row generator only. Elimination is exact in Python.
    with TemporaryDirectory(dir=HERE, ignore_cleanup_errors=True) as temp:
        table, rows, program = [Path(temp) / x for x in ("tags", "relations", "rotate")]
        run(["clang++", "-O3", "-std=c++17", "-ftrapv", str(HERE / "rotations.cpp"),
             "-o", str(program)], check=True)
        with table.open("w") as f:
            print(len(tags), file=f)
            for x, y, a, b in tags:
                print(x, y, len(a), len(b), *a, *b, file=f)
        with table.open("rb") as f, rows.open("wb") as g:
            run([str(program)], stdin=f, stdout=g, check=True)
        # Check a deterministic sample against the separate expansion.
        sample = {i * (len(tags)-1) // 511 for i in range(512)}
        observed = []
        with rows.open() as f:
            for line in f:
                i, *v = map(int, line.split())
                assert 0 <= i < len(tags) and v and len(v) % 2 == 0
                row = dict(zip(v[::2], v[1::2], strict=True))
                assert 2*len(row) == len(v) and all(0 <= j < len(tags) for j in row)
                assert all(row.values())
                if i in sample:
                    observed.append((i, row.copy()))
                yield i, row
        assert observed == list(python_rows(tags, pos, sorted(sample)))
        print("finite rotations checked against Python at", len(sample), "labels")


def finish(c, lines, use_python=False):
    tags = list(map(unpack, c["labels"]))
    pos = {t: i for i, t in enumerate(tags)}
    assert len(pos) == len(tags)
    el = {}
    for _, row in finite_rows(tags, pos, use_python):
        while row:
            r = max(row)
            v = row.pop(r)
            if r not in el:
                el[r] = {i: (-u//v if type(u) is type(v) is int and u % v == 0
                             else Fraction(-u, v)) for i, u in row.items()}
                break
            for i, u in el[r].items():
                row[i] = row.get(i, 0) + v*u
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
    assert a <= b and rem >= 0
    mass = Fraction(9, 32)
    M = (Fraction(a, 2) + mass*(b-a+rem)) / (4*c["scale"]**2)
    print("finite-rotation upper", M)
    return M


def sign(x, y):
    # symplectic sign directly from the two orderings of the Pauli product
    def z(x, y):
        return e1(x % 4, y % 4) + e1(x // 4, y // 4)

    return -1 if ((z(x, y) - z(y, x)) // 2) % 2 else 1


def mask(ts):
    a = 0
    for t in ts:
        a ^= int(t) % 16
    return a


def lift(desc, mat, spec=None):
    axes = [(0,) + p for p in permutations(range(1, 4))]
    m = defaultdict(lambda: [0] * len(mat[0]))
    center = [(0, 0, 1)]

    def re(k, p, q):
        return 4 * p[k // 4 % 4] + q[k % 4]

    if spec is not None:
        a, b, r, t, c, d = spec
        center = [
            (16 * a + x if x else 0, 16 * b + y if y else 0, sign(x, c) * sign(y, d))
            for x, y in product(range(16), repeat=2)
            if x & r == x and y & t == y
        ]
    for p, q in product(axes, repeat=2):
        if spec is not None and (re(c, p, q) != c or re(d, p, q) != d):
            continue
        for h, ((x, u, v), i, j) in enumerate(desc):
            k = rowscale(p, i) * rowscale(q, j)
            if not k:
                continue

            def move(w, p=p, q=q):
                return tuple((a & 48) + re(a, p, q) for a in w)

            z = m[x, move(u), move(v)]
            for l, t in enumerate(mat[h]):
                z[l] += k * t
    assert all(abs(t) < 2**62 for f in m.values() for t in f)
    return center, m


def others(data):
    out = Counter()

    def add(x, y, items, z):
        out[(x, y, tuple(items))] += 4 * z

    def pair(a, b):
        return [(0, v) for v in a] + [(1, v) for v in b]

    for q, rows, F in data.get("variations", []):
        # Use a column Gram product before applying either boundary condition.
        for (x, u), i in zip(rows, F, strict=True):
            for (y, v), j in zip(rows, F, strict=True):
                assert mask(u) == mask(v) == q
                count = sum(r * t for r, t in zip(i, j, strict=True))
                w = pair([], u[::-1] + v)
                if x == y:
                    for h in range(4):
                        add(x, h, w, count)
                add(x, y, w, -count)

    def projector(x):
        for t in range(16):
            a = t & [15, 12, 3, 0][x]
            b = t ^ a
            yield pair([16 * x + a] if a else [], [16 * x + b] if b else [])

    for kind, s, z in data.get("equations", []):
        if kind == "eig":
            x, y, a, b = s
            for k in range(4):
                for P in projector(y):
                    add(x, k, pair(a, b) + P, z)
                for P in projector(x):
                    add(k, y, P + pair(a, b), -z)
        elif kind == "skew":
            x, a, b = s
            assert mask(a + b) == 0
            for k in range(4):
                add(x, k, pair(a, b), z)
                add(x, k, list(reversed(pair(a, b))), -z)
        else:
            assert kind == "rotation"
            (x, y, a, b), i, j, d, k = s
            w = [mask(a + b)] + a + b
            w[k] ^= (i ^ j) * d
            phases = []
            for l, t in enumerate(w):
                if t // d % 4 in (i, j):
                    v = w.copy()
                    v[l] ^= (i ^ j) * d
                    g, idx = rphase(v[1:])
                    assert idx == v[0]
                    phases.append(g)
                    z0 = (
                        z
                        * (-1 if (phases[0] - g) % 4 else 1)
                        * (1 if t // d % 4 == i else -1)
                    )
                    add(x, y, pair(v[1 : len(a) + 1], v[len(a) + 1 :]), z0)
    assert all(type(z) is int and abs(z) < 2**120 for z in out.values())
    return [(x, y, w, z) for (x, y, w), z in out.items() if z]


def direct_joints(c):
    """Use the polarization identity and expand all 16 terms without reduction."""
    for q, mode, K, Z, F in c.get("joint", []):
        assert mode in ("sym", "skew", "bob")
        lookup = {(k, x, tuple(w)): r for (k, x, w), r in zip(K, F)}
        assert len(lookup) == len(K)
        for (k, x, w), r in lookup.items():
            if mode == "bob":
                assert k == 1 or not any(r)
            else:
                assert [a if mode == "sym" else -a for a in r] == lookup[k, x, w[::-1]]

        width = len(F[0])

        def zeros(width=width):
            return defaultdict(lambda: [0] * width)

        negative = zeros()

        def add(table, pos, coeffs, mult):
            if not mult:
                return
            dest = table[pos]
            for i, f in enumerate(coeffs):
                dest[i] += mult * f

        def emit(table, mult, denom):
            terms = {r: a for r, a in table.items() if any(a)}
            assert all(abs(t) < 2**62 for v in terms.values() for t in v)
            if terms:
                yield [(0, 0, mult)], terms, denom

        for x in range(4):
            plus = zeros()
            minus = zeros()
            inp = zeros()
            for (party, y, v), fs in zip(K, F):
                if y != x:
                    continue
                a, b = ((), tuple(v)) if party else (tuple(v), ())
                assert mask(a + b) == q
                for j in range(4):
                    add(plus, (j, a, b), fs, 1 + (x == j))
                    add(minus, (j, a, b), fs, 1 - (x == j))
                add(negative, (x, a, b), fs, 1)
            for (y, j, a, b), fs in zip(Z, F[len(K) :], strict=True):
                if y != x:
                    continue
                assert all(t % 1600 == 0 for t in fs)
                f = [t // 16 for t in fs]
                for u in range(16):
                    s = u & [15, 12, 3, 0][x]
                    t = u ^ s
                    A = (16 * x + s,) if s else ()
                    B = (16 * x + t,) if t else ()
                    aa = A + tuple(a)
                    bb = B + tuple(b)
                    h, r = rphase([q] + list(A + B) + [q] + a + b)
                    h0, r0 = rphase(aa + bb)
                    assert r == r0 and (h - h0) % 2 == 0
                    sig = 1 if (h - h0) % 4 == 0 else -1
                    add(inp, (j, aa, bb), f, sig)
            for pos, z in inp.items():
                add(plus, pos, z, 2)
                add(minus, pos, z, -2)
                add(negative, pos, z, 1)
            yield from emit(plus, 1, 4)
            yield from emit(minus, -1, 4)
            yield from emit(inp, 23013, 10000)
        yield from emit(negative, -1, 1)


def write_table(c, path):
    with open(path, "w") as f:
        print(len(c["labels"]), c["scale"], file=f)
        for x, y, a, b in c["labels"]:
            print(x, y, len(a), len(b), *a, *b, file=f)
        extra = list(direct_joints(c))
        print(len(c["squares"]) + len(c.get("centers", [])) + len(extra), file=f)
        lists = [(None, d, v) for d, v in c["squares"]] + c.get("centers", [])
        for spec, desc, F in lists:
            center, expanded_rows = lift(desc, F, spec)
            print(len(expanded_rows), len(F[0]), len(center), len(center), file=f)
            for u in center:
                print(*u, file=f)
            for (x, a, b), v in expanded_rows.items():
                print(x, len(a), len(b), *a, *b, *v, file=f)
        for center, expanded_rows, den in extra:
            print(
                len(expanded_rows),
                len(next(iter(expanded_rows.values()))),
                len(center),
                den,
                file=f,
            )
            for u in center:
                print(*u, file=f)
            for (x, a, b), v in expanded_rows.items():
                print(x, len(a), len(b), *a, *b, *v, file=f)
        ns = others(c)
        print(len(ns), file=f)
        for x, y, w, z in ns:
            print(
                x,
                y,
                1 if z > 0 else -1,
                len(w),
                *(t for p in w for t in p),
                abs(z),
                file=f,
            )


def count(c, lines):
    tags = list(map(unpack, c["labels"]))
    out = Counter(dict(zip(tags, map(int, lines), strict=True)))
    primary = run_path(str(CERT / "verify.py"))
    rank = primary["eliminate"](out, tags)
    a, b = (out.pop((i, i, (), ())) for i in range(2))
    remainder = sum(map(abs, out.values()))
    assert a <= b and remainder >= 0
    bound = (Fraction(7, 32)*a + Fraction(9, 32)*(b+remainder)) / (4*c["scale"]**2)
    print("paper order", rank, a, b, remainder, bound)
    return bound


HERE = Path(__file__).resolve().parent
CERT = HERE.parent / "certificate"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--python-rotations", action="store_true",
                        help="generate every finite rotation in Python (slower)")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Please run without -O")
    for x, y in product(range(16), repeat=2):
        flips = sum(bool(a and b and a != b) for a, b in
                    zip(divmod(x, 4), divmod(y, 4), strict=True))
        assert type(sign(x, y)) is int and sign(x, y) == (-1)**flips
    blob = (CERT / "variational.json.gz").read_bytes()
    ref = json.loads((CERT / "reference.json").read_text(encoding="ascii"))
    assert sha256(blob).hexdigest() == ref["certificate"]
    c = json.loads(gzip.decompress(blob))
    T = 0
    for q, mode, K, Z, F in c["joint"]:
        assert len(F) == len(K) + len(Z)
        assert all(type(i) is int and 0 <= i < 4 for x, j, a, b in Z for i in (x, j))
        for x, source in product(range(4), repeat=2):
            used = [f for f, (k, j, *_) in zip(F[len(K) :], Z, strict=True)
                    if k == x and j == source]
            T += sum(sum(map(abs, col)) ** 2 for col in zip(*used, strict=True))
    print("input cost", T)
    assert T == ref["input_cost"] and 4 * T <= c["scale"] ** 2
    with TemporaryDirectory(dir=HERE, ignore_cleanup_errors=True) as temp:
        rows = Path(temp) / "table"
        program = Path(temp) / "phase"
        run(
            [
                "clang++",
                "-O3",
                "-std=c++17",
                "-ftrapv",
                str(HERE / "physical.cpp"),
                "-o",
                str(program),
            ],
            check=True,
        )
        write_table(c, rows)
        with rows.open("rb") as f:
            raw = run([str(program)], stdin=f, stdout=-1, check=True).stdout
    print("physical ledger", sha256(raw).hexdigest())
    assert sha256(raw).hexdigest() == ref["ledger"]
    entries = raw.splitlines()
    assert len(entries) == len(c["labels"])
    print("ledger size", len(entries), "nonzero", sum(bool(int(t)) for t in entries))
    upper = finish(c, entries, args.python_rotations)
    assert 4 * upper < Fraction(23013, 10000)
    assert str(upper) == ref["finite_rotation_upper"]
    exact = count(c, entries)
    assert str(exact) == ref["upper"]
    assert 4 * exact < Fraction(23013, 10000)
    print("Independent expansion and both rational eliminations verified.")


if __name__ == "__main__":
    main()
