#!/usr/bin/env python3
"""Verify the residual comparisons in Residual bounds for two-copy quantum cloning.

Python 3.10+. By default check every scalar comparison and the variation projection.
With --ledger, reproduce the main residual classes from the digest-checked ledger.
With --full, first reconstruct all coefficients by the standard-library verifier.
With --rotations, verify the second column from the ledger (Clang++ with C++17).
The other modes require only Python's standard library.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
import gzip
from hashlib import sha256
import json
from pathlib import Path
from runpy import run_path


SCALE = 10**14
B = F(23013, 10000)
LOWER = 23 * 10**18
CERT = "a3732160d3f8fa6017499caba5b90ab5c046cc9108e8339e4396de67d8b83343"
LEDGER = "1167e3d40194d99f5d402150f0912b209c678d85ae2c61a5911eb2c09923e2f0"
PAIR = [(0, 0), (0, 3), (1, 1), (1, 2), (0, 1)]
DIAGONAL = 45991962854065677338009322608, 45991980198540876169100125104
MAIN = (730698049737579207856, 184823248664556828620, 1052708338339804421600,
        218732676792789242524, 739827786642857440944)
SECOND = (730965347262971815088, 185124212472092338380, 1053300717870342057312,
          219415992915744481884, 742260845192736010160)
EXPECTED = F(24433235845659522190276468280757901, 42499999609000000000000000000000000)
EXPECTED_SECOND = F(2931988301560651267796659238956703, 5099999953080000000000000000000000)
HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "certificate"


def check(x, reason):
    if not x:
        raise ValueError(reason)


def load(path, digest):
    data = path.read_bytes()
    check(sha256(data).hexdigest() == digest, "file digest " + path.name)
    return data


def joint_only(blob):
    """Extract the last section without holding all the coefficient factors."""
    from io import BytesIO
    flag = b'"joint":'
    buf = b""
    with gzip.GzipFile(fileobj=BytesIO(blob)) as f:
        while flag not in buf:
            chunk = f.read(65536)
            check(chunk, "no joint data")
            buf = buf[-len(flag):] + chunk
        buf = buf.split(flag, 1)[1] + f.read()
    data, _ = json.JSONDecoder().raw_decode(buf.decode("ascii"))
    return data


def mixed_rows(joint):
    item, = [x for x in joint if x[:2] == [0, "skew"]]
    _, _, gates, specs, factor = item
    check(len(specs) + len(gates) == len(factor), "factor height")
    return [(r, c) for r, c in zip(specs, factor[len(gates):], strict=True)
            if r[0] in (1, 2)]


def projection(rows):
    def total(*vs):
        return [sum(col) for col in zip(*vs, strict=True)]

    def times(x, a):
        return [x * t for t in a]

    def dot(a, b):
        return sum(x * y for x, y in zip(a, b, strict=True))

    C, L, M, Z = [], [], [], []
    check(len(rows) == 20, "mixed input count")
    for x in (1, 2):
        a = 4 if x == 1 else 1
        b = 5 - a
        letters = [[x, x, [a*i], []] for i in (1, 2, 3)]
        letters += [[x, x, [], [48+b*i]] for i in (1, 2, 3)]
        plain = [[x, j, [], []] for j in range(4)]

        def take(label):
            row, = [v for r, v in rows if r == label]
            check(len(row) == 76 and all(type(t) is int for t in row), "input row")
            return row

        C.extend(take(plain[x]))
        L.extend(take(plain[3-x]))
        M.extend(total(take(plain[0]), take(plain[3]), times(-2, take(plain[3-x]))))
        Z.extend(total(*(take(r) for r in letters)))
    d = dot(Z, Z)
    check(d == 21027529264933877760000, "fourth vector")
    w = total(times(2500, C), times(3249, L), times(1020, M))
    proj = total(times(d, w), times(-dot(w, Z), Z))
    check(dot(proj, Z) == 0, "projection")
    check(dot(proj, L) < 0 < dot(proj, M), "gradient")
    rem = dot(proj, w) - 2500**2 * d * 4 * LOWER
    check(rem == 74209966173593701666731817334088420556800000000 > 0, "slope margin")
    print("Positive projection margin", rem)


def comparison(row):
    d0, d1 = DIAGONAL
    r00, r03, r11, r12, r01 = row
    check(min(row) >= 0, "residual masses")
    # The two mixed questions give a factor 1/2. Only 00 versus 11 gives 1/4.
    p0 = d0 + r00 + F(r03, 4) + F(17*r01, 60)
    p1 = d1 + r11 + F(r12, 2) + F(15*r01, 68)
    check(p0 < p1, "orientation of the mass estimate")
    D2 = SCALE**2
    earlier = F(91983948513304816060781332261, 16*D2)
    threshold = F(519839, 100000)
    check(4*earlier < B and 4*earlier - 1 < F(3249, 2500), "initial bound")
    q = F(887, 1000)
    v = (q/2 + F(1, 8)) / (q*q - F(1, 4))
    cap = v / (threshold - 4*q + 2*v)
    m = F(3513, 12500)
    check(q > F(1, 2) and v > 0 and threshold > 4*q, "three questions")
    check(0 < cap == F(18950000000, 67429272997) < m, "mixed mass")
    check((threshold-1)/8 * (F(1, 2)-m)/m > F(51, 125), "overlap ratio")
    check(4*LOWER < D2, "slope")
    out = (p0*(F(1, 2)-m) + p1*m - 4*B*LOWER) / (4*(D2-4*LOWER))
    check((threshold+4)/16 < out < earlier, "comparison interval")
    return out


def labels_only(blob):
    """Read the label list alone, using the layout of the digest-pinned file."""
    from io import BytesIO
    with gzip.GzipFile(fileobj=BytesIO(blob)) as src:
        buf = src.read(20*1024**2)
    flag = b'"labels":'
    at = buf.index(flag)+len(flag)
    end = buf.index(b']],"', at)+2
    return json.loads(buf[at:end])


def finite(labels, raw):
    """Use the second checker's separately implemented rotation equations."""
    fn = run_path(str(HERE / "variational_direct.py"))
    tags = list(map(fn["unpack"], labels))
    pos = {k: i for i, k in enumerate(tags)}
    coeff = list(map(int, raw.splitlines()))
    check(len(pos) == len(tags) == len(coeff) == 345296, "rotation inputs")
    pivots = {}
    count = 0
    for _, row in fn["finite_rows"](tags, pos, False):
        count += 1
        while row:
            p = max(row)
            a = row.pop(p)
            if p not in pivots:
                pivots[p] = {j: F(-b, a) for j, b in row.items()}
                break
            for j, b in pivots[p].items():
                z = row.get(j, 0) + a*b
                if z:
                    row[j] = z
                else:
                    row.pop(j, None)
    check(count == 792507 and len(pivots) == 154496, "finite pivots")
    for p in sorted(pivots, reverse=True):
        for j, a in pivots[p].items():
            coeff[j] += a*coeff[p]
        coeff[p] = 0
    vals = dict(zip(tags, coeff, strict=True))
    check(tuple(vals.pop((i, i, (), ())) for i in range(2)) == DIAGONAL, "finite diagonal")
    totals = Counter()
    for k, v in vals.items():
        totals[k[:2]] += abs(v)
    check(set(totals) == set(PAIR), "finite classes")
    check(tuple(totals[k] for k in PAIR) == SECOND, "five finite-rotation classes")
    print("Finite-rotation classes", *(totals[k] for k in PAIR))


def summary():
    # Bracket the gap by isolating the root in (9,10) of the increasing cubic.
    def cubic(t):
        return t**3-14*t*t+47*t-26
    lo = F(57481515620563046788964345, 10**26)
    hi = lo+F(1, 10**26)
    check(9 < 16*lo < 16*hi < 10 and cubic(16*lo) < 0 < cubic(16*hi), "lower bound")
    unit = 10**20
    a = (EXPECTED-hi)*unit
    b = (EXPECTED-lo)*unit
    k = a.numerator//a.denominator
    check(k < a < b < k+1, "gap interval")
    print(f"Gap strictly between 0.{k:020d} and 0.{k+1:020d}")


def reduce(labels, raw):
    helpers = run_path(str(SOURCE / "verify.py"))
    tags = [helpers["checked_key"](row) for row in labels]
    words = raw.decode("ascii").splitlines()
    check(len(tags) == len(set(tags)) == len(words) == 345296, "order")
    values = Counter(dict(zip(tags, map(int, words), strict=True)))
    check(sum(bool(v) for v in values.values()) == 238130, "ledger")
    # Differentiating the masks leaves the pair class unchanged.
    check({k[:2] for k in tags} == set(PAIR), "pair classes")
    pivots = 0
    for pair in PAIR:
        keys = [k for k in tags if k[:2] == pair]
        pivots += helpers["eliminate"](values, keys)
        for func in helpers.values():
            if hasattr(func, "cache_clear"):
                func.cache_clear()
        print("Completed", pair, "cumulative pivots", pivots, flush=True)
    check(pivots == 138481, "pivots")
    diag = tuple(values.pop((i, i, (), ())) for i in range(2))
    check(diag == DIAGONAL, "diagonals")
    charges = Counter()
    for key, val in values.items():
        charges[key[:2]] += abs(val)
    check(tuple(charges[p] for p in PAIR) == MAIN, "five main residual classes")
    print("Main classes", *(charges[p] for p in PAIR))


def refined_upper(base, reference):
    """Use after the base replay has reproduced this certificate's signed ledger."""
    check(base == F(91983948513304816060781332261, 16*SCALE**2), "base upper")
    check(reference["ledger"] == LEDGER and reference["certificate"] == CERT, "reference")
    raw = gzip.decompress((SOURCE / "ledger.txt.gz").read_bytes())
    check(sha256(raw).hexdigest() == LEDGER, "ledger digest")
    blob = load(SOURCE / "variational.json.gz", CERT)
    projection(mixed_rows(joint_only(blob)))
    reduce(labels_only(blob), raw)
    answer = comparison(MAIN)
    check(answer == EXPECTED < base, "refined value")
    return answer


def main():
    parser = ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--ledger", action="store_true")
    group.add_argument("--full", action="store_true")
    group.add_argument("--rotations", action="store_true")
    args = parser.parse_args()
    blob = load(SOURCE / "variational.json.gz", CERT)
    projection(mixed_rows(joint_only(blob)))
    check(sum(MAIN) == 2926790100177587141544, "main total")
    check(sum(SECOND) == 2931067115713886702824, "second total")
    a, b = comparison(MAIN), comparison(SECOND)
    check(a == EXPECTED < F(57489967225, 10**11), "main value")
    check(b == EXPECTED_SECOND < F(57489967227, 10**11), "second value")
    print("Main bound", a)
    print("Finite-rotation bound", b)
    summary()
    if not (args.full or args.ledger or args.rotations):
        print("Checked the variation and arithmetic. Residual classes taken as inputs.")
        return
    raw = gzip.decompress((SOURCE / "ledger.txt.gz").read_bytes())
    check(sha256(raw).hexdigest() == LEDGER, "ledger digest")
    if args.rotations:
        finite(labels_only(blob), raw)
        return
    if args.full:
        data = json.loads(gzip.decompress(blob))
        fn = run_path(str(SOURCE / "variational.py"))
        upper, digest = fn["verify"](data)
        check(digest == LEDGER, "full ledger")
        check(upper == F(91983948513304816060781332261, 16*SCALE**2), "base comparison")
        labels = data["labels"]
        del data
    else:
        labels = labels_only(blob)
    reduce(labels, raw)
    print("Main residual classes verified.")


if __name__ == "__main__":
    main()
