#!/usr/bin/env python3
"""Exact checker for variational identities on Bell-accepted vectors.

All functional identities are reconstructed here. Input data consist only of
legal words, integer coefficients, integer factors and an elimination order.
The finite-dimensional limiting argument is explained in the manuscript.
"""

import gzip
import json
import sys
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
from pathlib import Path
from runpy import run_path

core = run_path(str(Path(__file__).with_name("verify.py")))
check, integer, checked_key, join, sign, charge, moment = (
    core[k]
    for k in ["check", "integer", "checked_key", "join", "sign", "charge", "moment"]
)
letters = core["letters"]
masks = core["ALLOWED"]


def emit(out, x, y, a, b, z):
    tag, s = moment(x, y, a, b)
    if s:
        out[tag] += s * z


def variation(out, block):
    """One family of local isometric variations on Bob's system."""
    q, descriptors, factors = block
    check(0 <= integer(q) < 16, "Pauli charge")
    rows = []
    for x, b in descriptors:
        check(0 <= integer(x) < 4, "variation anchor")
        w = letters(b, 1)
        check(charge(w) == q, "inconsistent Bob charge")
        rows.append((x, w))
    check(len(rows) == len(factors) > 0, "local factor height")
    for f in factors:
        check(
            len(f) == len(factors[0]) and all(type(k) is int for k in f), "local factor"
        )
    for (x, u), a in zip(rows, factors, strict=True):
        for (y, v), b in zip(rows, factors, strict=True):
            z = 4 * sum(r * t for r, t in zip(a, b, strict=True))
            if z:
                w = join(u[::-1], v)
                if x == y:
                    for j in range(4):
                        emit(out, x, j, (), w, z)
                emit(out, x, y, (), w, -z)


def pieces(player, x):
    yield ()
    for p in range(1, 16):
        if p & masks[player][x] == p:
            yield (16 * x + p,)


def half(out, x, y, a, b, z):
    """Add 16 z Re <g_x, D(a,b) P_y (sum_j g_j)>."""
    for u, v in product(pieces(0, y), pieces(1, y)):
        sg = sign(charge(b), charge(u))
        for j in range(4):
            emit(out, x, j, join(a, u), join(b, v), sg * z)


def rotation(out, k, p, q, place, j, z):
    """Rotate axes p,q and differentiate at the identity."""
    x, y, a, b = checked_key(k)
    check({integer(p), integer(q)} < {1, 2, 3} and p != q, "rotation plane")
    check(integer(place) in (1, 4), "slot")
    parent = [charge(a + b), *a, *b]
    check(
        0 <= integer(j) < len(parent) and parent[j] // place % 4 in (p, q),
        "rotation position",
    )
    parent[j] ^= place * (p ^ q)
    first = None
    for i, v in enumerate(parent):
        d = v // place % 4
        if d not in (p, q):
            continue
        child = parent.copy()
        child[i] ^= place * (p ^ q)
        w = tuple(child[1:])
        check(child[0] == charge(w), "referee index")
        phase = core["rotation_phase"](w, place)
        if first is None:
            first = phase
        check((phase - first) % 2 == 0, "phase mismatch")
        emit(
            out,
            x,
            y,
            w[: len(a)],
            w[len(a) :],
            z * (1 if d == p else -1) * (1 if phase == first else -1),
        )


def equation(out, record):
    kind, descriptor, w = record
    z = 4 * integer(w)
    if kind == "eig":
        x, y, a, b = checked_key(descriptor)
        half(out, x, y, a, b, z)
        half(out, y, x, a[::-1], b[::-1], -z * sign(charge(a), charge(b)))
    elif kind == "skew":
        x, a, b = core["checked_row"](descriptor)
        check((not a or not b) and charge(a + b) == 0, "local generator")
        for j in range(4):
            emit(out, x, j, a, b, z)
            emit(out, x, j, a[::-1], b[::-1], -z)
    elif kind == "rotation":
        rotation(out, *descriptor, z)
    else:
        raise ValueError("unknown equality")


def stabilizer(c, d):
    # Simultaneous axis permutations preserving two Pauli masks.
    return tuple(p for p in core["AXES"] if p[c] == c and p[d] == d)


@core["CACHE"]
def corr(left, right, c, d):
    group = stabilizer(c, d)
    return [
        (
            p,
            sum(
                core["weight"](left, q) * core["weight"](right, tuple(q[i] for i in p))
                for q in group
            ),
        )
        for p in group
    ]


@core["CACHE"]
def relative(coeff, rown, indices):
    c, d = coeff
    x, a, b = rown
    i, j, k, l = indices
    data = Counter()
    for (p, u), (q, v) in product(corr(i, k, c // 4, d // 4), corr(j, l, c % 4, d % 4)):
        if u * v:
            data[(x, core["relabel"](a, p, q), core["relabel"](b, p, q))] += u * v
    return [(r, t) for r, t in data.items() if t]


def middle(out, block):
    spec, desc, F = block
    a, b, p, q, c, d = map(integer, spec)
    check(
        0 <= a < 4 and 0 <= b < 4 and p & masks[0][a] == p and q & masks[1][b] == q,
        "center masks",
    )
    check(p & q == 0 and c & p == c and d & q == d, "center characters")
    # Axis stabilizer must also preserve the mask supports, which are whole slots.
    check(p in (0, 3, 12, 15) and q in (0, 3, 12, 15), "center support")
    center = []
    for u, v in product(range(16), repeat=2):
        if u & p == u and v & q == v:
            A = (16 * a + u,) if u else ()
            B = (16 * b + v,) if v else ()
            center.append((A, B, sign(u, c) * sign(v, d)))
    N = len(center)
    rows = [(core["checked_row"](r), integer(i), integer(j)) for r, i, j in desc]
    check(len(rows) == len(F) > 0, "center factor height")
    for h in F:
        check(len(h) == len(F[0]) and all(type(v) is int for v in h), "center factor")
    for i, ((x, g, h), u, v) in enumerate(rows):
        for j in range(i + 1):
            z = (4 if i == j else 8) * sum(
                t * r for t, r in zip(F[i], F[j], strict=True)
            )
            check(z % N == 0, "center denominator")
            if z == 0:
                continue
            row, k, l = rows[j]
            left_a, left_b = g[::-1], h[::-1]
            gh = charge(h)
            for (y, f, w), n in relative((c, d), row, (u, v, k, l)):
                r = z // N * n
                for A, B, sg in center:
                    # D(g,h)* D(A,B) D(f,w)
                    e = join(join(left_a, A), f)
                    t = join(join(left_b, B), w)
                    s = sign(gh, charge(e)) * sign(charge(B), charge(f))
                    emit(out, x, y, e, t, r * s * sg)


def corrected_row(x, a, b):
    """Remove letters stabilizing the ket on the right (including their sign)."""
    if b and b[-1] // 16 == x:
        b = b[:-1]
    if a and a[-1] // 16 == x:
        return (x, a[:-1], b), sign(a[-1] % 16, charge(b))
    return (x, a, b), 1


def projected(q, x, row):
    """Return the integral expansion of 16 R_q P_x R_q D(row) g."""
    j, a, b = row
    out = Counter()
    for u, v in product(pieces(0, x), pieces(1, x)):
        k, s = corrected_row(j, join(u, a), join(v, b))
        out[k] += s * sign(charge(v), charge(a)) * sign(q, charge(u + v))
    return [(k, t) for k, t in out.items() if t]


def joint(out, block):
    """Joint response and accepted-vector variations. B = 23013/10000."""
    q, mode, gates, inputs, F = block
    check(0 <= integer(q) < 16, "joint charge")
    check(mode in ("bob", "skew", "sym"), "joint mode")
    n = len(gates)
    check(n + len(inputs) == len(F) > 0, "variation factor height")
    for row in F:
        check(len(row) == len(F[0]) and all(type(t) is int for t in row), "factor")
    coefficients = {}
    G, Z = [], []
    for i, (party, x, v) in enumerate(gates):
        check(integer(party) in (0, 1) and 0 <= integer(x) < 4, "local gate")
        w = letters(v, party)
        check(charge(w) == q, "wrong gate charge")
        check((party, x, w) not in coefficients, "duplicate gate row")
        coefficients[party, x, w] = F[i]
        G.append((x, () if party else w, w if party else ()))
    for (party, x, w), r in coefficients.items():
        if mode == "bob":
            check(party or not any(r), "arbitrary directions only on Bob")
        else:
            s = 1 if mode == "sym" else -1
            check(
                coefficients.get((party, x, w[::-1])) == [s * t for t in r],
                "gate has incorrect adjoint symmetry",
            )
    for x, j, a, b in inputs:
        check(0 <= integer(x) < 4, "input branch")
        Z.append((x, projected(q, x, core["checked_row"]((j, a, b)))))

    def dot(i, j):
        return 4 * sum(a * b for a, b in zip(F[i], F[j], strict=True))

    entry = core["entry"]

    def add(left, right, t):
        k, s = entry(left, right)
        if s:
            out[k] += s * t

    for i, (x, a, b) in enumerate(G):
        for j, (y, c, d) in enumerate(G):
            t = dot(i, j)
            if t:
                add(G[i], G[j], -t)
                if x == y:
                    for h in range(4):
                        add((h, a, b), G[j], t)
        for j, (y, terms) in enumerate(Z):
            t = 2 * dot(i, n + j)
            check(t % 16 == 0, "mixed denominator")
            if t:
                for r, u in terms:
                    add(G[i], r, -(t // 16) * u)
                    if x == y:
                        for h in range(4):
                            add((h, a, b), r, (t // 16) * u)
    for i, (x, left) in enumerate(Z):
        for j in range(i + 1):
            y, right = Z[j]
            t = dot(n + i, n + j) * (1 if i == j else 2)
            t *= 13013 if x == y else -10000
            check(t % 2560000 == 0, "input denominator")
            if t:
                t //= 2560000
                for l, u in left:
                    for r, v in right:
                        add(l, r, t * u * v)
        if i % 24 == 0:
            entry.cache_clear()
    entry.cache_clear()


def input_cost(data):
    """Use Cauchy--Schwarz in the index of the source vector."""
    value = 0
    for _, _, gates, inputs, factor in data.get("joint", []):
        check(len(gates) + len(inputs) == len(factor) > 0, "variation factor height")
        for x, j, a, b in inputs:
            check(0 <= integer(x) < 4, "input branch")
            core["checked_row"]((j, a, b))
        for column in zip(*factor[len(gates) :], strict=True):
            totals = Counter()
            for t, (x, j, *_) in zip(column, inputs, strict=True):
                totals[x, j] += abs(integer(t))
            value += sum(v * v for v in totals.values())
    return value


def mass_upper(endpoint, mixed, rest, scale):
    # In the limit 7/32 <= a0 <= a1 <= 9/32, a0+a1=1/2.
    # The paper proves this from the eigenvector equation and the
    # three-question inequality with a=b=7/8, c=12/11, l=1.
    check(0 < scale and 0 <= rest and endpoint <= mixed, "incorrect mass weights")
    return Fraction(7*endpoint + 9*(mixed+rest), 128*scale**2)


def verify(data):
    tags = list(map(checked_key, data["labels"]))
    D = integer(data["scale"])
    check(D > 0, "scale")
    out = Counter()
    for x, y in product(range(4), repeat=2):
        emit(out, x, y, (), (), D**2)
    for j, b in enumerate(data["squares"]):
        core["squares"](out, b)
        print("squares", j + 1, len(out), flush=True)
    for j, b in enumerate(data.get("centers", [])):
        middle(out, b)
        print("center", j + 1, len(out), flush=True)
    for b in data.get("variations", []):
        variation(out, b)
    for b in data.get("joint", []):
        joint(out, b)
        print("joint", b[:2], len(out), flush=True)
    for record in data.get("equations", []):
        equation(out, record)
    print("equations", Counter(t for t, k, v in data.get("equations", [])), len(out))
    # Sorted ledger in the exact order used for the independent comparison.
    T = input_cost(data)
    check(4 * T <= D**2, "input cost too large")
    print("input cost T", T)
    known = set(tags)
    check(all(not v or k in known for k, v in out.items()), "ledger incomplete")
    raw = "".join(str(out[k]) + "\n" for k in tags).encode("ascii")
    digest = sha256(raw).hexdigest()
    print("ledger before rotation elimination", digest)
    pivots = core["eliminate"](out, tags)
    a, b = [out.pop((i, i, (), ()), 0) for i in range(2)]
    rest = sum(map(abs, out.values()))
    upper = mass_upper(a, b, rest, D)
    print("rotation pivots", pivots)
    print("diagonals", a, b)
    print("absolute residual", rest)
    print("upper", upper)
    if data.get("joint"):
        # This check and the cost check rule out 4*omega >= B.
        check(4 * upper < Fraction(23013, 10000), "variational slope test failed")
    return upper, digest


def preflight(directory):
    """Check the published bytes and cost before expanding the square blocks."""
    reference = json.loads((directory / "reference.json").read_text(encoding="ascii"))
    blob = (directory / "variational.json.gz").read_bytes()
    check(sha256(blob).hexdigest() == reference["certificate"], "certificate digest")
    data = json.loads(gzip.decompress(blob))
    cost = input_cost(data)
    check(cost == integer(reference["input_cost"]), "input cost mismatch")
    check(4 * cost <= integer(data["scale"]) ** 2, "input cost too large")
    return data, reference


def verified_upper(directory):
    data, reference = preflight(directory)
    upper, digest = verify(data)
    check(digest == reference["ledger"], "ledger mismatch")
    check(str(upper) == reference["upper"], "bound mismatch")
    print("Primary certificate, input cost, ledger and bound match.")
    return upper, reference


def main():
    if len(sys.argv) > 2:
        raise SystemExit("Usage: variational.py [certificate.json.gz]")
    if len(sys.argv) == 1:
        upper, _ = verified_upper(Path(__file__).resolve().parent)
    else:
        blob = Path(sys.argv[1]).read_bytes()
        upper, _ = verify(json.loads(gzip.decompress(blob)))
    # Outward rounding after the exact calculation, with no float conversion.
    u = -(-upper.numerator * 10**20 // upper.denominator)
    i, f = divmod(u, 10**20)
    print("upper rounded up", f"{i}.{f:020d}")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, TypeError, ValueError, OSError, EOFError, ArithmeticError) as exc:
        raise SystemExit(f"Certificate check failed ({type(exc).__name__}) {exc}") from exc
