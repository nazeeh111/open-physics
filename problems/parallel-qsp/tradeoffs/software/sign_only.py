"""A confidence interval for tr(rho^k R(rho)) from k-cycle signs alone.

Input needs k>=2, q>=1, a sparse Chebyshev target, failure probability
and one mass histogram. Pointer and gap records are never consulted.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
from check import insist, load, nat, rational
from confidence import low_high, outward, up_sqrt
from plan_check import log_upper

BASE = Path(__file__).resolve().parents[1]/"statistics"


def root_interval(p, k, bits):
    n = 1 << bits
    if p in (0, 1):
        return p, p
    lo, hi = 0, n
    while hi-lo > 1:
        m = (lo+hi)//2
        if p.denominator*m**k <= p.numerator << (bits*k):
            lo = m
        else:
            hi = m
    return Q(lo, n), Q(hi, n)


def interval(data, bits=56):
    k, q = nat(data["k"], 2), nat(data["q"], 1)
    delta = rational(data["failure"])
    insist(0 < delta < 1 and bits >= 1, "failure and precision")
    m = data["mass"]
    n, w = nat(m["rounds"], 1), nat(m["positive_signs"])
    insist(w <= n, "positive signs")
    seen = set()
    target = []
    for j, c in data["chebyshev"]:
        insist(nat(j) <= 2*k*q and j not in seen, "degree or repeated frequency")
        seen.add(j)
        target.append((j, rational(c)))
    size = sum(abs(c) for _, c in target)
    insist(size > 0, "empty target")

    # The Bernoulli KL divergence dominates the squared distance of
    # the square-root vectors. Apply the two binomial tail bounds.
    a = Q(n-w, n)
    r = up_sqrt(log_upper(2/delta)/n)
    sq = up_sqrt(a)
    upper = min(Q(1), (sq+r)**2)
    lower = max(Q(0), sq-Q(1, 1 << 55)-r)**2
    p0, p1 = max(Q(0), 1-2*upper), min(Q(1), 1-2*lower)
    if p0 > p1:
        return -size, size
    # lambda^k <= p <= lambda^(k-1). All other eigenvalues are <=1/2.
    x0 = root_interval(p0, k-1, bits)[0]
    x1 = root_interval(p1, k, bits)[1]
    for _ in range(3):
        err = min((1-x0)**k, Q(1, 1 << (k-1)), p1)
        top = max(Q(0), p0-err)
        x0 = max(x0, root_interval(top, k, bits)[0])
    c, d = (x0+x1)/2, (x1-x0)/2
    minimum = maximum = Q(0)
    for j, t in target:
        lo, hi = low_high(j, c, d, x1)
        minimum += min(t*lo, t*hi)
        maximum += max(t*lo, t*hi)
    ends = [v*y for v in (top, p1) for y in (minimum, maximum)]
    return max(-p1*size, min(ends)-size*err), min(p1*size, max(ends)+size*err)


def replay(root, write):
    import csv
    from report import decimal, as_csv
    with (root/"confidence.csv").open() as src:
        cases = list(csv.DictReader(src))
    out = []
    for row in cases:
        raw = load(root/(row["case"]+".json"))
        lo, hi = outward(*interval(raw))
        need = ["k", "q", "failure", "mass", "chebyshev"]
        insist((lo, hi) == outward(*interval({key:raw[key] for key in need})),
               "sign-only invariance")
        covered = lo <= Q(row["true_lo"]) <= Q(row["true_hi"]) <= hi
        out.append(dict(case=row["case"], cycles=raw["mass"]["rounds"],
                        lower=decimal(lo, 9, True), upper=decimal(hi, 9),
                        width=decimal(hi-lo, 9), covered=covered))
        print(out[-1], flush=True)
    dest = root/"signs.csv"
    table = as_csv(out)
    if write:
        dest.write_text(table)
    insist(table.encode() == dest.read_bytes() and len(out) == 8, "signs table differs")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("record", nargs="?", type=Path)
    parser.add_argument("--root", type=Path, default=BASE)
    parser.add_argument("--write", action="store_true")
    opt = parser.parse_args()
    if opt.record:
        raw = load(opt.record)
        print("interval", *outward(*interval(raw)), "failure <=", raw["failure"])
    else:
        replay(opt.root, opt.write)
