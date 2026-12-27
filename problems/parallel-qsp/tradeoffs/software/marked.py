"""Interlacing and angle balancing on the marked-root family.

The represented root is a dyadic endpoint of an isolating interval. Costs
refer to the rational input. Real factor norms use lower samples and full
Bernstein subdivision trees. The common leading normalization cancels.
"""
import argparse
from fractions import Fraction as Q
from pathlib import Path

from check import insist, load, multiply, enclosure, nat
from angle_check import audit, cosine
from report import as_csv, decimal

ROOT = Path(__file__).resolve().parent.parent/"angular"
SCALE = 1 << 40
SIZES = [(2, 16), (2, 32), (3, 16), (3, 32), (4, 16), (4, 32), (5, 24), (6, 24)]


def marks(k, n):
    j = (k+2)//4  # nearest to (k+1)/4, ties down
    selected = set(range(j)) | set(range(n-j, n))
    selected.update(i*n//(k-2*j+1) for i in range(1, k-2*j+1))
    insist(len(selected) == k and n >= 16, "marks too close")
    return j, selected


def series(k, n):
    j, _ = marks(k, n)
    a = Q(2*j-1, k)
    rho = 1-Q(8, n)
    seq = [Q(1)]
    for i in range(1, n//2+1):
        seq.append(seq[-1]*rho*(i-1-a)/i)
    return seq


def test_sign(seq, n, b):
    x = Q(b, SCALE)
    values = [Q(1), x]
    for i in range(2, n+1):
        values.append(2*x*values[-1]-values[-2])
    return sum(c*values[n-2*j] for j, c in enumerate(seq))


def sites_at_dyadics(k, n):
    from poly import primitive, from_cheb
    terms = [Q(0)]*(n+1)
    for j, z in enumerate(series(k, n)):
        terms[n-2*j] = z
    f = primitive(from_cheb(terms))

    def sign(x):
        val = 0
        for j, a in enumerate(reversed(f)):
            val = x*val + (a << (40*j))
        return val

    grid = [round(cosine(Q(i, n))[0]*SCALE) for i in range(n+1)]
    ans = []
    for i in range(n):
        a, b = grid[i+1], grid[i]
        insist(sign(a)*sign(b) < 0, "grid failed to bracket a root")
        pos = sign(a)>0
        while b-a>1:
            mid = (a+b)//2
            if (sign(mid)>0) == pos:
                a = mid
            else:
                b = mid
        ans.append(a)
    return ans


def expand(k, sites):
    _, marked = marks(k, len(sites))
    return [x for i, x in enumerate(sites) for _ in range(k-int(i in marked))]


def generate(k, n):
    from angles import proposals, angle_proxies
    from poly import product, norm
    sites = sites_at_dyadics(k, n)
    bs = expand(k, sites)
    pts = [(Q(u, SCALE), 0, 0) for u in bs]
    data = angle_proxies(pts, k)
    groups = proposals(data, k, len(bs))
    bins = {"cyclic": groups["angle-stride"], "angles": groups["angles"]}
    snake = [[] for _ in range(k)]
    for i in range(len(bs)):
        snake[i % k if (i//k)%2 == 0 else k-1-i % k].append(i)
    bins["snake"] = snake

    def witness(row):
        p = product([[-bs[i], SCALE] for i in row])
        return norm(p, bits=18)[2:]
    return dict(sites=sites, angle_balance=data, full=witness(range(len(bs))),
                trials={name: [[row, witness(row)] for row in bins[name]] for name in bins})


def verify(k, n, proof):
    a, seq = proof["sites"], series(k, n)
    insist(len(a) == n and all(type(b) is int and -SCALE < b < SCALE for b in a)
           and all(x > y+1 for x, y in zip(a, a[1:])), "invalid isolators")
    for b in a:
        insist(test_sign(seq, n, b)*test_sign(seq, n, b+1) <= 0, "root sign")
    bs = expand(k, a)
    count = len(bs)
    insist(count == k*(n-1), "object count")
    pts = [(Q(u, SCALE), 0, 0) for u in bs]
    rows = proof["trials"]
    insist(set(rows) == {"angles", "cyclic", "snake"}, "method list")
    angle = audit(pts, k, [g for g, _ in rows["angles"]], proof["angle_balance"])
    report = dict(k=k, q=n-1, span=decimal(angle["angle_width"], 9))
    whole = [1]
    for t in bs:
        whole = multiply(whole, [-t, SCALE])
    lo, hi = enclosure(whole, proof["full"])
    insist(lo>0, "zero full bound")
    for name in ("cyclic", "snake", "angles"):
        groups = rows[name]
        insist(len(groups) == k and all(len(g)==n-1 for g, _ in groups) and
               sorted(nat(i) for g, _ in groups for i in g) == list(range(count)), "partition")
        if name == "cyclic":
            insist(all(g == list(range(i, count, k)) for i, (g, _) in enumerate(groups)),
                   "cyclic order")
        if name == "snake":
            for j, (g, _) in enumerate(groups):
                insist(g == [i*k+(j if i%2==0 else k-1-j) for i in range(n-1)], "snake order")
        test, lower, upper = [1], 1, 1
        for row, witness in groups:
            p = [1]
            for i in row:
                p = multiply(p, [-bs[i], SCALE])
            test = multiply(test, p)
            u, v = enclosure(p, witness)
            lower, upper = lower*u, upper*v
        insist(whole == test and lower > 0, "product mismatch")
        report[name+"_lo"] = decimal(lower/hi, 8, lower=True)
        report[name+"_hi"] = decimal(upper/lo, 8)
    return report


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--root", type=Path, default=ROOT)
    arg.add_argument("--generate", action="store_true")
    arg.add_argument("--history", action="store_true")
    opts = arg.parse_args()
    rows = []
    if opts.generate:
        opts.root.mkdir(parents=True, exist_ok=True)
    for k, n in SIZES:
        path = opts.root/f"marked-{k}-{n-1}.json"
        if opts.generate and not path.exists():
            from poly import save
            trial = generate(k, n)
            verify(k, n, trial)
            save(path, trial)
        proof = load(path)
        rows.append(verify(k, n, proof))
        if opts.history:
            import json
            again = json.loads(json.dumps(generate(k, n), default=str))
            insist(again == proof, "generation drift")
        print(k, n-1, *(rows[-1][s+"_hi"] for s in ("cyclic", "snake", "angles")), flush=True)
    path = opts.root/"marked.csv"
    csv = as_csv(rows).encode()
    if opts.generate and not path.exists():
        path.write_bytes(csv)
    insist(path.read_bytes()==csv, "table drift")


if __name__ == "__main__":
    main()
