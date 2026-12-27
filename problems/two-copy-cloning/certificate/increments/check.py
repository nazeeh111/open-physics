#!/usr/bin/env python3
"""Verify a lower bound on six sums of second variations and three short squares.

Python 3.10 or later. No numerical solver is used. This calculation takes the
original signed comparison as input. See README.md for its separate replay.
"""

import gzip
import hashlib
import json
import sys
from argparse import ArgumentParser
from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent / "expanded"
CHECKS = HERE.parents[1] / "checks"
V = run_path(str(ROOT.parent / "variational.py"))
C = V["core"]
PREVIOUS = run_path(str(CHECKS / "commutators.py"))
check = C["check"]
entry = C["entry"]
E = 10**12
D = 10**15
# M times 10^8 times the cost Q + C/4 - delta*v/4 is integral.
M = 16 * E * D**2 // 10**8
B = 2301300000000
K = 2299558953600
DIGEST = "434ac9f9bdaf85616b3bd20f5aa96a040ee11b5c25bed42119dd11d6418eb61b"
LEDGER = "0e4f594541136a5636c07dd45f881816a236375beffade6c7dfefae7e852bdee"
A0, A1, U, END, MIX = [
    (i, j, (), ()) for i, j in [(0, 0), (1, 1), (0, 1), (0, 3), (1, 2)]
]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def pinned(path, digest):
    raw = path.read_bytes()
    check(hashlib.sha256(raw).hexdigest() == digest, "digest of " + path.name)
    return gzip.decompress(raw)


def fetch():
    # In the pinned, compact JSON, avoid allocating millions of Python
    # integers for the factors of the old long squares. The other verifier
    # reads each selected array by matching brackets.
    hashes = PREVIOUS["HASHES"]
    p = json.loads(pinned(ROOT / "projection.json.gz", hashes["projection"]))
    raw = pinned(ROOT / "factors.json.gz", hashes["factors"])
    reader = json.JSONDecoder()

    def array(i):
        data, used = reader.raw_decode(raw[i : i + 3_000_000].decode("ascii"))
        return data, i + used

    def get(key):
        mark = b'"' + key + b'":'
        return array(raw.index(mark) + len(mark))[0]

    check(raw.startswith(b'{"scale":1000000000000000,'), "factor scale")
    joint = get(b"joint")
    bob = get(b"variations")
    i = raw.index(b'"squares":[') + len(b'"squares":[')
    desc = []
    for n in [1784, 2166, 2362]:
        i = raw.index(b"[[[[", i)
        rows, i = array(i + 1)
        check(len(rows) == n and raw[i : i + 3] == b",[[", "long factor")
        desc.append([r for r in rows if len(r[0][1]) + len(r[0][2]) <= 1])
    check([len(r) for r in desc] == [34, 18, 6], "short rows")
    check(p["denominator"] == D and p["units"] == 10**20 and p["at"] == K, "old scales")
    check(len(joint) == len(bob) == 3, "variation count")
    return joint, bob, desc, p


def setup(joints, bob):
    # Append the Bob-only variations with their original zero increments.
    return joints + [[h, "bob", [[1, x, v] for x, v in g], [], f] for h, g, f in bob]


def add(out, left, right, c):
    k, s = entry(left, right)
    if s:
        out[k] += s * c


@cache
def proj(h, x, u):
    return V["projected"](h, x, u)


def pin(out, h, x, r, t, n):
    """Add n times the pairing with 16 R_h P_x R_h applied on the right."""
    if n:
        for u, v in proj(h, x, t):
            add(out, r, u, n * v)


def ok(r, h, x):
    # R_h D(r) preserves the accepted subspace if the referee factor cancels
    # and the remaining operations act on the player with no tested bit.
    return r[0] == x and (
        (not h and not r[1] and not r[2])
        or (not r[1] and x == 0 and C["charge"](r[2]) == h)
        or (not r[2] and x == 3 and C["charge"](r[1]) == h)
    )


def variations(out, blocks, test):
    """Accumulate Q_B(K,z) - Q_kappa(K,z-T), before the common scale."""
    for (h, mode, gates, inc, F), (anchors, t) in zip(blocks, test, strict=True):
        a = len(gates)
        Z = F[a:]
        incs = [(x, C["checked_row"]((j, c, d))) for x, j, c, d in inc]
        rows = [(x, C["checked_row"](r)) for x, r in anchors]
        check(all(type(w) is int for row0 in t for w in row0), "step integers")
        check(len(t) == len(rows) and all(len(w) == len(F[0]) for w in t), "step sizes")
        check(all(ok(r, h, x) for x, r in rows), "accepted correction")
        # The two projections in the squared norm contract to one.
        for i, (x, v) in enumerate(incs):
            for j in range(i + 1):
                y, w = incs[j]
                if x == y:
                    pin(
                        out,
                        h,
                        x,
                        v,
                        w,
                        (2 if i != j else 1) * (B - K) * dot(Z[i], Z[j]),
                    )
        for (x, r), T in zip(rows, t, strict=True):
            for (side, y, word), G in zip(gates, F[:a], strict=True):
                weight = 32 * E * dot(T, G)
                if not weight:
                    continue
                c, d = ((), tuple(word)) if side else (tuple(word), ())
                for j in range(4):
                    m = (x == y) - (j == y)
                    if m:
                        add(out, r, (j, c, d), weight * m)
            for (y, u), g in zip(incs, Z, strict=True):
                pin(out, h, y, r, u, 2 * (K * (x == y) - E) * dot(T, g))
            for (y, w), b in zip(rows, t, strict=True):
                add(out, r, w, 16 * (E - K * (x == y)) * dot(T, b))


def prices(out, desc, p, gap):
    """Add the short C squares and subtract the signed slope times gap/E."""
    for d, (_, c) in zip(desc, p["blocks"], strict=True):
        rr = [(C["checked_row"](v), i, j) for v, i, j in d]
        for (r, i, j), a in zip(rr, c, strict=True):
            for (w, k, l), b in zip(rr, c, strict=True):
                u = 4 * E * dot(a, b)
                if u:
                    for v, n in C["relative_orbit"](w, i, j, k, l):
                        add(out, r, v, u * n)
    for tag, side, w in p["eigen"]:
        out[C["checked_key"](tag)] -= 64 * 10**10 * gap * w


def extra(out, factors, blocks, W):
    """Subtract new Gram squares, ordered by block, then question."""
    mat = [
        (h, x, [C["checked_row"]((j, a, b)) for y, j, a, b in inc if x == y])
        for h, mode, gs, inc, f in blocks[:3]
        for x in range(4)
    ]
    mat.append((None, None, [C["checked_row"](r) for r in W]))
    for i, F in factors:
        check(0 <= i < len(mat), "block index")
        h, x, rows = mat[i]
        check(all(type(w) is int for r in F for w in r), "Gram factor integers")
        check(len(F) == len(rows) and len(set(map(len, F))) == 1, "factor size")
        for j, r in enumerate(rows):
            for k in range(j + 1):
                c = -(1 if j == k else 2) * 10**10 * dot(F[j], F[k])
                if h is None:
                    add(out, r, rows[k], 16 * c)
                else:
                    pin(out, h, x, r, rows[k], c)


def vlin(out, d, ell):
    slope = 0
    for term, y in d["eq"]:
        check(type(y) is int, "integer multiplier")
        op, *r = term
        if op == "diff":
            a, j = r
            # Nonzero derivatives in the order in certificate/verify.py.
            V0 = list(C["derivatives"](C["checked_key"](a)))[j]
            for k, w in V0.items():
                out[k] += 16 * 10**22 * y * w
        elif op in ("skew", "eig"):
            a = r[0] if op == "eig" else r
            W = Counter()
            V["equation"](W, (op, a, 1))
            for k, w in W.items():
                out[k] += 16 * 10**22 * y * w
        elif op == "trial":
            # The sum is 16 times a one-sided test. Reversal conjugates
            # the phase of the two words on the referee.
            k = C["checked_key"](r[0])
            x, z, a, b = k
            t = y
            if r[1] == -1:
                t *= C["sign"](C["charge"](a), C["charge"](b))
                x, z, a, b = z, x, a[::-1], b[::-1]
            else:
                check(r[1] == 1, "orientation")
            V["half"](out, x, z, a, b, 10**22 * t)
            out[k] -= 16 * 10**10 * ell * y
            slope += abs(y)
        else:
            raise ValueError(op)
    # The five nonnegative terms use the mass interval and the overlap bounds.
    for w, r in zip(
        d["linear"],
        [
            (9, -7, 0, 0, 0),
            (-16, 16, 0, 0, 0),
            (4, 0, 0, -16, 0),
            (0, 8, 0, 0, -16),
            (4, 4, -16, 0, 0),
        ],
        strict=True,
    ):
        check(w >= 0, "nonnegative multiplier")
        for a, b in zip((A0, A1, U, END, MIX), r):
            out[a] -= b * w * 10**22
    return slope


def totals(out):
    """Use both endpoints of 7/32 <= a <= 1/4, with b=1/2-a."""
    xx = [out[A0], out[A1]]
    rr = Counter()
    for k, v in out.items():
        if v and k not in (A0, A1):
            rr[k[:2]] += abs(v)
    r, s, t, u, v = [rr.pop(key, 0) for key in ((0, 0), (0, 1), (0, 3), (1, 1), (1, 2))]
    check(not rr, "boundary pair")
    p = 4 * xx[0] - 4 * r - s - t
    q = 4 * xx[1] - 4 * u - s - 2 * v
    return xx, [r, s, t, u, v], min(7 * p + 9 * q, 8 * p + 8 * q)


def expand(data, old):
    joint, bob, desc, p = old
    gap = data["gap"]
    check(type(gap) is int and 0 < gap < K, "gap")
    out = Counter()
    blocks = setup(joint, bob)
    variations(out, blocks, data["step"])
    check(len(out) == 617, "variation labels")
    prices(out, desc, p, gap)
    extra(out, data["factors"], blocks, data["rows"])
    slope = vlin(out, data, K - gap)
    return {key: v for key, v in out.items() if v}, slope


def digest(out):
    txt = "".join(str(k) + " " + str(v) + "\n" for k, v in sorted(out.items()) if v)
    return hashlib.sha256(txt.encode("ascii")).hexdigest()


def finish(out, slope, gap):
    check(len(out) == 642 and digest(out) == LEDGER, "signed ledger")
    check(slope == 447470138039510 and gap == 7200, "slope and trial")
    xx, rr, res = totals(out)
    z = Q(res, 128 * M)
    trial = Q(K - gap, E)
    check(Q(2299558, 10**6) < trial < Q(K, E) == PREVIOUS["TRIAL"], "trial range")
    old = PREVIOUS["bound"](PREVIOUS["FIRST"])
    check(old < Q(K, E) - Q(3999, 10**13), "input comparison")
    correction = 4 * z / 10**8
    radius = PREVIOUS["RATE"] + 4 * Q(9 * slope, 32 * E * 10**8)
    check(radius < Q(9, 200) and correction > old - trial, "payment")
    upper = (trial - (trial - old + correction) / (1 + radius)) / 4
    check(Q(2299558, 10**6) < 4 * upper < trial, "two cases")
    return upper, {
        "ledger_sha256": digest(out),
        "ledger_terms": len(out),
        "mass_coefficients": xx,
        "residual_totals": rr,
        "slope_numerator": slope,
        "scale": M,
        "payment": str(z),
        "absolute_slope_bound": str(radius),
        "trial_score": str(trial / 4),
    }


def result(targets, logs=None):
    if not __debug__:
        raise RuntimeError("assertions required")
    # This recomputes the scalar comparison from the existing signed table.
    # The old long factor products and elimination are not recomputed here.
    with redirect_stdout(sys.stderr):
        previous = PREVIOUS["result"]([], logs, tables_only=True)
    doc = json.loads(pinned(HERE / "steps.json.gz", DIGEST))
    out, slope = expand(doc, fetch())
    upper, fields = finish(out, slope, doc["gap"])
    check(upper < Q(previous["upper"]), "previous bound")
    lo, hi = map(Q, previous["strategy_open_interval"])
    cubic = run_path(str(CHECKS / "strategies.py"))["cubic"]
    r = PREVIOUS["INTERVAL"]["receipt"](lo, hi, upper, cubic, targets)
    r.update(
        fields,
        status="increment comparison using the earlier signed table",
        model="unrestricted and commuting two-copy quantum cloning",
        input_sha256=PREVIOUS["HASHES"],
        steps_sha256=DIGEST,
        previous_upper=previous["upper"],
    )
    return r


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--threshold",
        action="append",
        type=PREVIOUS["INTERVAL"]["threshold"],
        default=[],
    )
    parser.add_argument(
        "--logs",
        type=Path,
        nargs=2,
        metavar=("PRIMARY", "FINITE"),
        help="check the totals in the two earlier transcripts",
    )
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    r = result(args.threshold, args.logs)
    if args.json:
        print(json.dumps(r, indent=2, sort_keys=True))
        return
    print(r["status"])
    print("New ledger", r["ledger_terms"], r["ledger_sha256"])
    print("Payment", r["payment"])
    print("Upper bound", r["upper"])
    print("Rounded up", r["upper_rounded_up"])
    print("Gap strictly between", *r["gap_outward_decimal"])
    for item in r["comparisons"]:
        print(item["threshold"], item["value"])


if __name__ == "__main__":
    main()
