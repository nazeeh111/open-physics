"""Plan the released 21 walk programs and check the actual signed-shot laws.

Verification uses only the standard library and does not run any optimizer.
Only --generate (dual proposals) and --simulate (sampled record) use NumPy.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import prod, comb
from pathlib import Path
import json

from check import insist, load, cheb, target
from devices import selected
from instances import cases
from plan_check import fingerprint, readout, sampling, verify
from poly import save
from report import as_csv, BASE, SPECTRA, decimal, moments
from walk_check import probability

FOLDER = BASE.parent/"planning"
ERROR, FAILURE = Q(1, 40), Q(1, 20)


def signed_law(data, payload, spectrum):
    """Probabilities by row and count, each with [minus, plus]."""
    k, q, _ = target(data)
    insist(min(spectrum) >= 0 and sum(spectrum) == 1, "density spectrum")
    cert = payload["certificate"]
    def law(g):
        v = probability(g, 2*q)
        return [sum(x*cheb(j, a) for j, x in enumerate(v)) for a in spectrum]
    vectors = [law(g) for g in payload["walk"]["gates"]]
    def L(p):
        return sum(x*y for x, y in zip(spectrum, p))
    def split(p, signal):
        return [(p-signal)/2, (p+signal)/2]
    rows = []
    if cert["kind"] == "product":
        success = prod(L(p) for p in vectors)
        signal = sum(x**k*prod(p[h] for p in vectors) for h, x in enumerate(spectrum))
        power = sum(x**k for x in spectrum)
        rows = [[split(1-success, power-signal), split(success, signal)]]
    else:
        cursor = 0
        for line, (weight, _) in zip(cert["rows"], sampling(payload), strict=True):
            signs = (line["local"] is not None)+line["odd"]
            sg = vectors[cursor:cursor+signs]
            cursor += signs
            n = line["trials"]
            coin = vectors[cursor] if n else [Q(0)]*len(spectrum)
            cursor += int(n > 0)
            probs = []
            for j in range(n+1):
                def count(x):
                    return comb(n, j)*x**j*(1-x)**(n-j)
                signal = sum(x**k*count(coin[h])*prod(2*p[h]-1 for p in sg)
                             for h, x in enumerate(spectrum))
                probs.append(split(weight*count(L(coin)), weight*signal))
            rows.append(probs)
        insist(cursor == len(vectors), "gate consumption")
    masses = [v for row in rows for pair in row for v in pair]
    insist(min(masses) >= 0 and sum(masses) == 1, "signed law normalization")
    return rows


def test_law(data, payload, budget, spectrum):
    rows = signed_law(data, payload, spectrum)
    ideal, mean, second = moments(data, payload["certificate"], payload["walk"], spectrum)
    m = v = y = Q(0)
    t = budget["tilt"]
    for (_, scores), probs in zip(sampling(payload), rows, strict=True):
        for score, (minus, plus) in zip(scores, probs, strict=True):
            m += score*(plus-minus)
            v += score**2*(plus+minus)
            y += 6*score/(6+(t*score)**2)*(plus-minus)
    insist(m == mean and v == second, "moment mismatch")
    insist(v <= budget["second"] and abs(m-ideal) <= budget["bias"], "moment bound")
    insist(2*abs(y-m) <= t*budget["second"], "rational score expectation")
    return rows


def simulated(payload, name, shots, rows):
    import numpy as np
    rng = np.random.default_rng(241219043)
    p = np.array([float(v) for r in rows for pair in r for v in pair])
    counts = iter(map(int, rng.multinomial(shots, p/p.sum())))
    return dict(method=name, program=fingerprint(payload),
                rows=[[[next(counts), next(counts)] for pair in r] for r in rows])


def menu(name, dual):
    folder = BASE/name
    pool = {}
    for method in selected()[name]:
        cert = load(folder/(method+".json"))
        walk = load(folder/(method+".walk.json"))
        pool[method] = dict(certificate=cert, walk=walk)
        if method != "effects":
            pool[method]["dual"] = dual[method]
    return dict(format="pqsp-program-1", candidates=pool)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=FOLDER)
    ap.add_argument("--generate", action="store_true")
    ap.add_argument("--simulate", action="store_true")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--export", choices=list(selected()), help="emit a checked menu")
    ap.add_argument("--output", type=Path, help="fresh file for --export")
    args = ap.parse_args()
    if args.generate:
        args.root.mkdir(parents=True, exist_ok=True)
    if args.export or args.output:
        insist(args.export and args.output and not args.output.exists()
               and not args.output.is_symlink() and not args.write, "fresh menu output required")
    budgets, laws = [], 0
    for name, methods in selected().items():
        if args.export and name != args.export:
            continue
        folder = BASE/name
        data = load(folder/"input.json")
        original, _, _, tail = cases()[name]
        insist(data == json.loads(json.dumps(original, default=str)), "example definition")
        dest = args.root/(name+".json")
        if args.generate and not dest.exists():
            import plan
            weights = {m:plan.dual(data["q"], load(folder/(m+".walk.json")))
                       for m in methods if m != "effects"}
            save(dest, weights)
        payload = menu(name, load(dest))
        best, info = verify(data, payload, ERROR, FAILURE, tail, methods)
        insist(best is not None, "insufficient bias budget")
        if args.export:
            save(args.output, payload)
            insist(load(args.output) == payload, "changed menu")
            print(name, "--tail", tail, "selected", best, "shots", info[best]["shots"])
            return
        for method in methods:
            entry, run = info[method], payload["candidates"][method]
            for state, spectrum in SPECTRA.items():
                rows = test_law(data, run, entry, spectrum)
                laws += 1
                if (name, method, state) == ("edge-2-4","effects","mixed"):
                    path = args.root/"histogram.json"
                    if args.simulate:
                        trial = simulated(run, method, entry["shots"], rows)
                        if not path.exists():
                            save(path, trial)
                        insist(trial == load(path), "different simulated counts")
                    record = load(path)
                    insist(record["program"] == fingerprint(run) and best == record["method"] ==
                           method, "histogram identification")
                    result = readout(run, entry, record["rows"])
                    print("example rational readout", decimal(result), flush=True)
            row = dict(case=name, method=method, chosen=method == best,
                       range_hi=decimal(entry["bound"]), second_hi=decimal(entry["second"]),
                       depth=entry["depth"], bias_hi=decimal(entry["bias"]),
                       range_shots=entry["range_shots"], shots=entry["shots"],
                       copies=entry["copies"], calls=entry["calls"])
            budgets.append(row)
            print(name, method, entry["range_shots"], entry["shots"], best, flush=True)
    table = as_csv(budgets)
    dst = args.root/"budgets.csv"
    if args.write:
        dst.write_text(table)
    insist(table.encode() == dst.read_bytes(), "budget table differs")
    print("Verified", len(budgets), "programs and", laws, "signed laws")


if __name__ == "__main__":
    main()
