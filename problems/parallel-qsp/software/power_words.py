"""Same-cap word comparisons for T_m^(2p). Use Python integers and fractions.

At small powers, materialize three expansions and verify their coefficients
in the monomial basis. Use independently checked LP certificates when small.
Compare a stopping construction with the exact formula at large powers.
"""

from argparse import ArgumentParser
from collections import defaultdict
from csv import DictWriter
from fractions import Fraction as Q
from io import StringIO
from math import ceil, comb
from pathlib import Path

from algebra import power
from basis_check import identity, verify_lp
from cases import cheb
from power_exact import price
from verify import integer, read, require

# All small even-order LP problems at nominal cap <= 23 in this panel.
PAIRS = tuple((m, p) for p in range(1, 24, 2) for m in (2, 4, 6, 8, 10) if m * p <= 46)


def simple(m, p):
    h = m // 2
    letters = [m] * (p - 1)
    return [[letters, "1"], [[h] + letters, "-4"], [[h, h] + letters, "4"]]


def stopped(m, p):
    """Expand the stopping proof and coalesce identical words."""
    require(
        integer(m, 2) % 2 == 0 and integer(p, 1) % 2 == 1, "even m and odd p needed"
    )
    if p == 1:
        return simple(m, p)
    q = (p - 1) // 2
    u = Q(1, 2**p)
    out = defaultdict(Q)

    def add(j, a, c):
        out[(m,) * a + (2 * m,) * j] += c

    for j in range(q):
        add(j, p - 2 * j - 1, Q(1, 2 ** (2 * j + 1)))
        if j:
            for n in range(2 * j + 1, p):
                add(j, p - n, Q(1, 2**n))
            add(j, 1, 2 * u)
    # y, 2y^(p-1) and y^p, for y=T_(2m).
    out[m,] += 2 * u
    out[()] -= u
    for k, multiple in ((p - 1, 2), (p, 1)):
        for i in range(k + 1):
            r = abs(k - 2 * i)
            weight = u * multiple * Q(comb(k, i), 2**k)
            out[()] += weight
            if r:
                letter = m * r // 2
                out[letter,] -= 8 * weight
                out[letter, letter] += 8 * weight
    return [[list(w), str(a)] for w, a in sorted(out.items()) if a]


def trials(a):
    return ceil(73780 * a**2)


def capped_runs(p, m=None):
    """Bounds for the best same-cap rule using the article and finite LPs."""
    if integer(p, 1) % 2 == 0:
        return 73780, 73780
    if p >= 15:
        # The lower bound is strictly above one. Append one letter to
        # each side of the p=15 expansion repeatedly for the upper bound.
        require(trials(price(15)) == 73781, "ceiling")
        return 73781, 73781
    if p == 3:
        # The listed finite programs give equality in these orders.
        upper = trials(Q(33, 13))
        if (m, 3) in PAIRS:
            return upper, upper
        return trials(1 + Q(1, 8) + Q(17, 32)), upper
    a = {1: Q(9), 5: Q(1073, 1024)}[p] if p < 7 else price(p)
    return trials(a), trials(a)


def check_words(m, p, terms):
    poly = power(cheb(m), 2 * p)
    support, cost, depth = identity(poly, 2, terms)
    require(depth <= m * p // 2, "degree cap")
    # Total number of selectors with definite parity across both bins.
    work = sum(abs(c) * sum(w) for w, c in support.items()) / cost
    return cost, depth, work


def verify_case(folder, m, p, build=False):
    poly = power(cheb(m), 2 * p)
    cap = m * p // 2
    path = folder / f"t{m}-{p}.lp.json"
    if build and not path.exists():
        from basis import certificate
        from solve import save

        save(certificate(poly, 2, cap, False, adaptive=True), path)
    proof = read(path)
    (lp, upper), depth, count = verify_lp(poly, 2, cap, False, proof)
    terms = proof["coefficients"]
    value, d, queries = check_words(m, p, terms)
    require(lp == upper == value and d == depth == cap, "incorrect price")
    first, _, _ = check_words(m, p, simple(m, p))
    second, _, _ = check_words(m, p, stopped(m, p))
    require(
        first == 9 and 1 + Q(4, 9 * p * 2**p) <= lp <= min(first, second),
        "word inequality",
    )
    require(second <= 1 + Q(50, 2**p), "stopping bound")
    require(
        lp == ({1: Q(9), 3: Q(33, 13), 5: Q(1073, 1024)}[p] if p < 7 else price(p)),
        "price identity",
    )
    lo, hi = capped_runs(p, m)
    require(lo <= trials(lp) <= hi, "trial interval")
    return {
        "order": m,
        "power": p,
        "cap": cap,
        "words": count,
        "terms": len(terms),
        "optimal_mass": str(lp),
        "optimal_runs": trials(lp),
        "expected_queries_for_lp": str(queries * trials(lp)),
        "simple_runs": trials(first),
        "stopped_mass": str(second),
        "stopped_runs": trials(second),
    }


def replay(folder, build=False):
    if build:
        folder.mkdir(parents=True, exist_ok=True)
    sink = StringIO()
    writer = None
    for m, p in PAIRS:
        row = verify_case(folder, m, p, build)
        if writer is None:
            writer = DictWriter(sink, fieldnames=list(row), lineterminator="\n")
            writer.writeheader()
        writer.writerow(row)
        print(m, p, row["words"], row["optimal_mass"], row["optimal_runs"], flush=True)
    path = folder / "certified.csv"
    data = sink.getvalue().encode()
    if build and not path.exists():
        path.write_bytes(data)
    require(path.read_bytes() == data, "changed word table")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--build", action="store_true")
    args = parser.parse_args()
    replay(args.folder, args.build)
