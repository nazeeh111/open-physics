"""Replay every comparison using continuous arithmetic on the original roots."""
import argparse
from fractions import Fraction as Q
from math import ceil, prod
from pathlib import Path

from cases import CASES
from certify import assess, audit, classification, verify
from endpoint import allocate
from packet_io import problem, read, require


HERE = Path(__file__).resolve().parent
BITS = 22


def reference(data):
    """Coordinate-ordered cyclic allocation, using the published order."""
    k, _, sites = problem(data)
    rows = [[0]*len(sites) for _ in range(k)]
    cursor = 0
    for j in sorted(range(len(sites)), key=lambda j: sites[j][:2]):
        count = sites[j][-1]
        for i, row in enumerate(rows):
            row[j] = count//k+int((i-cursor) % k < count % k)
        cursor = (cursor+count) % k
    return rows


def published(key, k):
    tables = read(HERE/"refs.json")
    if key not in tables:
        return None
    profile = tables[key]
    if "rows" in profile:
        return profile["rows"]
    return [[int(j == i) for j in profile["packet_of_site"]] for i in range(k)]


def canonical(rows):
    return tuple(sorted(tuple(r) for r in rows))


def display(result):
    if result is None:
        return "-"
    bounds = result["amplitude_millionths"]
    if bounds is None:
        return "log_"+str(result["log_cost"])
    lo, hi = bounds
    power = max(0, len(str(lo))-9)
    step = 10**power
    return f"[{lo//step},{(hi+step-1)//step}]e{power-6}"


def exact(name, data, rows, result):
    k, n, roots = problem(data)
    claim = None
    if name == "small":
        def pairings(items):
            if not items:
                yield ()
            for i in range(1, len(items)):
                for rest in pairings(items[1:i]+items[i+1:]):
                    yield ((items[0], items[i]),)+rest

        def peak(h, t):
            x = Q(5*h, 6*(h+t))
            return max(1, x**h*(5-6*x)**t)

        values = []
        for pairs in pairings(tuple(range(8))):
            counts = [sum(i < 3 for i in pair) for pair in pairs]
            values.append(prod(peak(h, 2-h) for h in counts)/peak(3, 5))
        claim = min(values)
        require(len(values) == 105 and
                prod(peak(h, t) for h, t in rows)/peak(3, 5) == claim,
                "small optimum")
    elif name == "paired":
        require(all(row[j] == row[j+1] for row in rows for j in range(1, 9, 2)),
                "missing reflected pairs")
        require(all(2*x*x <= 1 and h == 0 for x, h, _ in roots), "bad reflected pair")
        claim = Q(1)
    elif name == "rare":
        # On [0,1] the amplitude is x^6 ((1+B)x-B)^(n-6).
        b = Q(1025, 1024)
        require(b**(n-6)*6**6 <= n**6 and b**511 < 512 and
                all(row[0] <= 1 for row in rows), "two-site peak")
        claim = b**(512*(k-6))
    if claim is not None:
        l, h = result["amplitude_millionths"]
        require(l <= 10**6*claim <= h, "analytical optimum outside the certificate")


def purity_budget(data, proposals):
    width = Q(25, 16)
    gamma = remainder = Q(0)
    _, _, roots = problem(data)
    for (x, h, _), (y, j, _) in zip(roots[::2], roots[1::2], strict=True):
        require(x+y == Q(1, 2) and h == j, "bad reflection")
        r2 = (y-Q(1, 4))**2
        v = 1/(r2+h)**2
        u = 2*(r2-h)*v
        require(0 <= width*v <= u and u*width < 1, "pair bounds")
        gamma += u
        remainder += max(v, u*u/(2*(1-u*width)))
    lam = gamma-remainder*width
    bias = Q(2193, 500000)
    require(lam > 0 and Q(9, 16)*remainder/lam**2+width*abs(gamma-Q(86371, 10000)) <= bias,
            "Gaussian bias")
    term = total = Q(1)
    for i in range(1, 30):
        term *= Q(3689, 1000*i)
        total += term
    require(total > 40, "log 40 upper bound")
    values = []
    for result in proposals:
        cost = Q(result["amplitude_millionths"][1], 10**6)
        values.append(ceil(2*Q(3689, 1000)*cost**4/(Q(1, 40)-bias)**2))
    print("purity_trials_aligned_cyclic_published", *values)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--match", action="store_true", help="also refind all interval witnesses")
    parser.add_argument("--case", choices=CASES)
    args = parser.parse_args()
    print("case n k m t branch tail pivots cells H_up_ppm E_up_ppm ordered adaptive fixed signed null coordinate published")
    for name, source in CASES.items():
        if args.case and name != args.case:
            continue
        data = source()
        k, n, _ = problem(data)
        proof = read(HERE/"records"/(name+".json"))
        rows, stats = allocate(data)
        require(proof["aligned"] and proof["bits"] == BITS and proof["rows"] == rows,
                "assignment drift")
        facts, result, visits = verify(data, proof)
        require(facts["branch"] == stats["path"] and proof["cut"] == stats["cut"],
                "branch or threshold mismatch")
        if args.match:
            require(assess(data, rows, BITS)[0] == result, "witness drift")
        exact(name, data, rows, result)
        _, _, h, exponent = classification(data, proof)
        memo = {canonical(rows): result}
        tuned, meta = allocate(data, adaptive=True)
        audit(data, tuned, True, meta["cut"])
        fixed, _ = allocate(data, fixed=True)
        audit(data, fixed, True, -1)
        signed, _ = allocate(data, aligned=False)
        audit(data, signed, False)
        pivot, pstats = allocate(data, pivots=True)
        audit(data, pivot, True, pstats["cut"], True)
        items = [result]
        for layout in (tuned, fixed, signed, pivot, reference(data), published(name, k)):
            if layout is None:
                items.append(None)
                continue
            key = canonical(layout)
            if key not in memo:
                memo[key] = assess(data, layout, BITS)[0]
            items.append(memo[key])
        print(name, n, k, facts["minority"], facts["t"], facts["branch"], stats["tail"], pstats["moves"], visits,
              ceil(10**6*h), ceil(10**6*exponent), *map(display, items), flush=True)
        if name == "purity":
            purity_budget(data, (items[0], items[5], items[6]))


if __name__ == "__main__":
    main()
