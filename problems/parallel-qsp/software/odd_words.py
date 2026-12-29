"""Optimal signed amplitudes for odd Chebyshev order, and exact small LPs."""

from argparse import ArgumentParser
from collections import defaultdict
from csv import DictWriter
from fractions import Fraction as Q
from io import StringIO
from math import ceil
from pathlib import Path

from algebra import power
from basis_check import identity, verify_lp
from cases import cheb
from power_exact import emit, expansion, price
from verify import integer, read, require

CASES = tuple(
    (m, p)
    for p in (1, 3, 5, 7)
    for m in range(3, 42, 2)
    if p == 1 or (p in (3, 5) and m * p <= 45) or (m, p) == (3, 7)
)


def value(m, p):
    """Closed forms from the paper. No general p=3 formula is assumed."""
    require(integer(m, 3) % 2 == 1 and integer(p, 1) % 2 == 1, "odd m,p needed")
    if p == 1:
        return {3: Q(19, 2), 5: Q(29, 3)}.get(m, Q(10))
    if p == 5:
        return Q(2145, 2048) if m == 3 else Q(1073, 1024)
    return price(p)


def at_one(m):
    a = (m - 1) // 2
    b = a + 1
    if m == 3:
        return {(): Q(5, 4), (1, 1): -3, (1, 2): 4, (2,): Q(-5, 4)}
    if m == 5:
        return {
            (): Q(4, 3),
            (1, 2): Q(-4, 3),
            (2,): Q(-4, 3),
            (2, 3): 4,
            (3,): Q(-5, 3),
        }
    return {(): 1, (a, b): 4, (1, a): -2, (a,): -1, (b,): Q(-3, 2), (a - 1,): Q(1, 2)}


def coefficients(m, p):
    """Packed signed expansion. At p=3 this is the uniform upper bound."""
    require(integer(m, 3) % 2 and integer(p, 1) % 2, "odd m,p")
    a = m * p // 2
    b = a + 1
    if p == 1:
        ans = at_one(m)
    elif p == 3:
        ans = defaultdict(Q, {(m, m): Q(3, 2), (m,): Q(-9, 16)})
        for v, z in at_one(3 * m).items():
            ans[v] += Q(z) / 16
    elif p == 5:
        if m == 3:
            weights = {
                (): -25,
                (1, 8): -32,
                (3, 3): 144,
                (3, 3, 3, 3): 2064,
                (3, 3, 6): 1880,
                (6, 6): 41,
                (7,): -24,
                (7, 8): 64,
                (8,): -16,
            }
            ans = {w: Q(n, 4096) for w, n in weights.items()}
        else:
            weights = {
                (): -9,
                (m, m): 80,
                (m,) * 4: 1040,
                (m, m, 2 * m): 920,
                (2 * m, 2 * m): 25,
                (a, b): 32,
                (a,): -16,
                (b,): -16,
                (1,): -8,
            }
            ans = {w: Q(n, 2048) for w, n in weights.items()}
    else:
        # Scale the positive remainder from order two, discarding its
        # two half-index terms in favor of consecutive full letters.
        ans = defaultdict(Q)
        for left, right, c in emit(2, p, *expansion(p)):
            word = left + right
            if word in ((p,), (p, p)):
                continue
            require(all(j % 2 == 0 for j in word), "nonintegral scaled letter")
            ans[tuple(sorted(j * m // 2 for j in word))] += c
        e = Q(2, 4**p)
        ans[()] += 2 * e
        ans[a, b] += 8 * e
        ans[a,] -= 4 * e
        ans[b,] -= 4 * e
        ans[1,] -= 2 * e
    return [[list(w), str(c)] for w, c in sorted(ans.items()) if c]


def verify_identity(m, p):
    _, cost, depth = identity(power(cheb(m), 2 * p), 2, coefficients(m, p))
    require(depth <= (m * p + 1) // 2, "capacity")
    # At m=3 the W_(a-1) term from W_9 is also W_m and cancels
    # part of the negative coefficient in the cubic identity.
    cubic = Q(21, 8) if m == 3 else Q(43, 16)
    require(cost == (cubic if p == 3 else value(m, p)), "formula price")
    return cost


def lp(folder, m, p, build=False):
    poly = power(cheb(m), 2 * p)
    b = (m * p + 1) // 2
    dst = folder / f"t{m}-{p}.lp.json"
    if build and not dst.exists():
        from basis import certificate
        from solve import save

        proof = certificate(poly, 2, b, False, adaptive=True)
        verify_lp(poly, 2, b, False, proof)
        save(proof, dst)
    proof = read(dst)
    (lo, hi), depth, count = verify_lp(poly, 2, b, False, proof)
    require(lo == hi and depth <= b, "signed optimum")
    formula = verify_identity(m, p)
    require((lo == formula if p != 3 else lo <= formula), "price mismatch")
    work = max(sum(w) for w, c in proof["coefficients"])
    return {
        "order": m,
        "power": p,
        "cap": b,
        "words": count,
        "amplitude": str(lo),
        "runs": ceil(73780 * lo**2),
        "depth": depth,
        "max_queries": work,
        "terms": len(proof["coefficients"]),
    }


def replay(folder, build=False):
    if build:
        folder.mkdir(parents=True, exist_ok=True)
    data = StringIO()
    for i, (m, p) in enumerate(CASES):
        row = lp(folder, m, p, build)
        if i == 0:
            writer = DictWriter(data, list(row), lineterminator="\n")
            writer.writeheader()
        writer.writerow(row)
        print(m, p, row["words"], row["amplitude"], flush=True)
    for m, p in [(3, 9), (5, 11), (7, 13), (9, 15), (3, 23)]:
        verify_identity(m, p)
    target = folder / "certified.csv"
    raw = data.getvalue().encode()
    if build and not target.exists():
        target.write_bytes(raw)
    require(target.read_bytes() == raw, "signed table differs")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--build", action="store_true")
    parser.add_argument("--show", nargs=2, type=int, metavar=("M", "P"))
    args = parser.parse_args()
    if args.show:
        print("Amplitude", verify_identity(*args.show))
        for w, c in coefficients(*args.show):
            print(c, w)
    else:
        replay(args.folder, args.build)
