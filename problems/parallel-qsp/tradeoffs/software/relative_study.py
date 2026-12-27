"""Relative-error benchmark. Run from any directory, with or without NumPy."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
from json import loads, dumps
from instances import witness
from poly import save, to_cheb
from check import load, insist
from report import BASE, as_csv, decimal, shots
from relative_check import verify


def cases():
    # k, q, D, exceptional count, reciprocal of ordinary site
    for k, end in [(2,7), (3,6), (4,6), (5,4)]:
        for q in range(4, end+1):
            yield k, q, 8, 1, 5
    yield 2, 12, 16, 1, 11
    yield 4, 10, 32, 2, 11


def spec(k, q, d, r, m):
    a = witness(2*r, d//(2*r), m)
    raw = dict(k=k, q=q, basis="chebyshev", coefficients=to_cheb(a), relative_error="1/100")
    return loads(dumps(raw, default=str))


def row(k, q, d, r, m, proof):
    inp = spec(k, q, d, r, m)
    data = verify(inp, proof)
    b = Q(m+1, m-1)
    # With r endpoint roots, use r full bins containing one apiece.
    # The other bins carry d-r*q ordinary roots. Test them at -1.
    insist(d >= r*q and r <= k and d <= k*q and
           b**q*(q-1)**(q-1) <= (1+b)*q**q, "exact baseline")
    exact = b**(2*(d-r*q))
    lo, hi = data["algebraic"]
    eps = Q(inp["relative_error"])
    insist(list(map(Q, proof["trials"]["original"]["quotient"])) == [1], "exact multiplier")
    baseline = data["trials"]["original"]
    insist(baseline[0] <= exact <= baseline[1], "original differs from analytic result")
    insist(data["norm"][0] <= 1 <= data["norm"][1], "input scale")
    insist(data["compiled_error"] <= eps and data["multiplier"] >= 1-eps,
           "dyadic implementation")
    name = data["choice"]
    pre = min(x[1] for n,x in data["trials"].items()
              if proof["trials"][n].get("form") != "bernstein")
    if k == 2 and d == 8:
        insist(data["optimal"], "two-thread optimum")
        if q == 5:
            insist(data["reason"] == "opposite endpoints" and
                   Q("5.967337889") < lo <= hi < Q("5.967337890"), "quartic example")
    if (k, q) in {(2,6), (2,7), (3,6), (4,5), (4,6), (2,12), (4,10)}:
        insist(data["optimal"] and lo == hi == 1-eps, "absolute minimum")
    if k == 4 and q == 5:
        insist(pre > 1 and data["multiplier"] == 1-eps, "dyadic adjustment")
    if k == 4 and q == 6:
        insist(data["multiplier"] == 1-eps, "a smaller cap already attains it")
    x, y = data["scaled_cost"]
    insist(x <= y <= data["multiplier"] and y >= 1-eps, "scaled cost")
    return dict(case=f"edge-{k}-{q}", D=d, k=k, q=q, r=r, m=m, exact=decimal(exact),
                spare=k*q-d, trials=len(data["trials"]), before_adjust=decimal(pre),
                method=name, proposal=proof["trials"][name]["proposal"],
                lower=decimal(lo, lower=True), upper=decimal(hi),
                optimal=data["optimal"], reason=data["reason"],
                relative_error=decimal(data["relative_error"]),
                dyadic_A=decimal(data["multiplier"]), dyadic_error=decimal(data["compiled_error"]),
                multiplier_floor=data["multiplier"] == 1-eps,
                scaled_lo=decimal(x, lower=True), scaled_hi=decimal(y),
                scaled_floor=x == y == 1-eps,
                shots=shots(data["multiplier"], data["compiled_error"]))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=BASE.parent/"relative", type=Path)
    parser.add_argument("--generate", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    rows = []
    available = {}
    for k, q, d, r, m in cases():
        out = args.root/f"edge-{k}-{q}"
        raw = spec(k, q, d, r, m)
        a, b = out/"input.json", out/"proof.json"
        if args.generate:
            from relative import solve
            out.mkdir(parents=True, exist_ok=True)
            if not a.exists():
                save(a, raw)
            insist(raw == load(a), "cannot resume on a different input")
            if not b.exists():
                tries = 10 if d > 8 else 4 if k == 3 or q == 4 else 1
                proof = solve(raw, adjust=tries,
                              reuse=available.get((k, d, r, m)))
                row(k, q, d, r, m, proof)
                save(b, proof)
        insist(raw == load(a), "input changed")
        proof = load(b)
        rec = row(k, q, d, r, m, proof)
        if rec["multiplier_floor"]:
            available[k,d,r,m] = proof
        print(rec["case"], rec["exact"], rec["upper"], rec["reason"], rec["multiplier_floor"],
              flush=True)
        rows.append(rec)
    path = args.root/"costs.csv"
    table = as_csv(rows)
    if args.write:
        path.write_text(table)
    insist(path.read_bytes() == table.encode(), "table drift")


if __name__ == "__main__":
    main()
