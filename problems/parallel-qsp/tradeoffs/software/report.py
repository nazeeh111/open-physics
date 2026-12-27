"""Replay the published proof grid using standard-library arithmetic."""
from fractions import Fraction as Q
from math import comb, factorial, prod
from pathlib import Path
from io import StringIO
import argparse
import csv
import json

import check
from check import insist, load
from instances import cases
from devices import selected
from bench import stamp
import walk_check

BASE = Path(__file__).resolve().parent.parent/"results"
SPECTRA = {"pure": [Q(1)], "mixed": [Q(2, 3), Q(1, 3)], "flat": [Q(1, 3)]*3}
PRECISION = Q(1, 40)
LOG40 = Q(3689, 1000)


def decimal(x, digits=12, lower=False):
    """Fixed decimal places rounded outwards using integers."""
    if x is None:
        return ""
    x = Q(x)
    n = 10**digits
    y = (x*n)//1 if lower else -((-x*n)//1)
    a, b = divmod(abs(y), n)
    return ("-" if y < 0 else "")+str(a)+"."+str(b).zfill(digits)


def shots(amplitude, bias):
    """Blank means the total error target is already exhausted by the bound."""
    if bias >= PRECISION:
        return None
    x = 2*LOG40*amplitude**2/(PRECISION-bias)**2
    return -((-x)//1)


def distributions(n, p):
    return [comb(n, i)*p**i*(1-p)**(n-i) for i in range(n+1)]


def moments(inp, cert, gates, state):
    """Exact scalar mean and second moment for the actual gate column."""
    k, q, target = check.target(inp)
    vectors = []
    for program in gates["gates"]:
        c = walk_check.probability(program, 2*q)
        v = [sum(y*check.cheb(i, x) for i, y in enumerate(c)) for x in state]
        insist(all(0 <= p <= 1 for p in v), "invalid probability")
        vectors.append(v)
    def marginal(v):
        return sum(a*b for a, b in zip(v, state))
    if cert["kind"] == "product":
        value = Q(cert["compiled"]["amplitude"])
        second = value**2*prod(marginal(v) for v in vectors)
        response = [value*prod(v[i] for v in vectors) for i in range(len(state))]
    else:
        value = Q(cert["bound"])
        response = [Q(0)]*len(state)
        second = Q(0)
        j = 0
        for row in cert["rows"]:
            n = row["trials"]
            b = Q(row["local"]["bound"]) if row["local"] else Q(1)
            sc = list(map(Q, row["table"]))
            top = max(map(abs, sc))
            if top == 0:
                raise ValueError("zero-weight row")
            nsign = (row["local"] is not None)+row["odd"]
            signs = vectors[j:j+nsign]
            j += nsign
            ps = vectors[j] if n else [Q(0)]*len(state)
            j += int(n > 0)
            # Conditional on the row, the signed payoff is +/- value*sc[i]/top.
            # The actual marginal count is a binomial with a trace probability.
            avg = sum(p*a*a for p, a in zip(distributions(n, marginal(ps)), sc))
            second += value*b*avg/top
            for i, p in enumerate(ps):
                score = sum(bi*ci for bi, ci in zip(distributions(n, p), sc))
                response[i] += b*score*prod(2*v[i]-1 for v in signs)
        insist(j == len(vectors), "gate plan shape")
    mean = sum(x**k*y for x, y in zip(state, response))
    ideal = sum(x**k*check.evaluate(target, x) for x in state)
    insist(0 <= second-mean**2 and second <= value**2, "second moment consistency")
    return ideal, mean, second


def as_csv(rows):
    s = StringIO()
    header = list(dict.fromkeys(x for row in rows for x in row))
    writer = csv.DictWriter(s, fieldnames=header, lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return s.getvalue()


def replay(root, selection=None):
    insist(sum(LOG40**j/factorial(j) for j in range(24)) > 40, "Hoeffding exponent")
    configs = cases()
    plans = selected()
    source_version = stamp()
    costs, observations = [], []
    for name in (selection or configs):
        cfg, methods, exact, truncation = configs[name]
        folder = root/name
        inp = load(folder/"input.json")
        insist(inp == json.loads(json.dumps(cfg, default=str)), "input differs from formula")
        k, q, a = check.target(inp)
        if not selection:
            names = {"input.json"} | {m+".json" for m in methods}
            names.update(m+".walk.json" for m in plans.get(name, []))
            insist(names == {f.name for f in folder.glob("*.json")}, "proof set "+name)
        for m in methods:
            cert = load(folder/(m+".json"))
            tag = cert["generation"]
            insist(tag["stamp"] == source_version, "generator version differs")
            insist(tag["method"] == m and tag["bits"] == 24 and tag["exhaustive"] == exact,
                    "generation settings")
            if m in {"exact", "carrier", "mesh"}:
                insist(cert["kind"] == "product" and cert["variant"] == m and
                       cert["exhaustive"] == exact and cert["seed"] == 19043 and
                       cert["samples"] == 40, "direct mode mismatch")
            else:
                insist(cert["kind"] == m, "proof class")
            result = check.verify(inp, cert)
            lo, hi = result["amplitude"]
            depth = cert["depth"] if m == "appendix" else 2*q
            raw = result.get("implemented", hi)
            bias = result["bias"]+result.get("rounding", 0)
            gate_error = None
            if m in plans.get(name, []):
                program = load(folder/(m+".walk.json"))
                bounds = walk_check.verify(inp, cert, program)
                depth = bounds["depth"]
                bias = bounds["total_bias"]
                gate_error = bounds["circuit_bias"]
                for label, spectrum in SPECTRA.items():
                    ideal, measured, second = moments(inp, cert, program, spectrum)
                    insist(abs(ideal-measured) <= bias, "spectral bias")
                    obs = dict(case=name, method=m, spectrum=label)
                    for key, z in (("ideal", ideal), ("mean", measured), ("second", second),
                                   ("variance", second-measured**2)):
                        obs[key+"_lo"] = decimal(z, lower=True)
                        obs[key+"_hi"] = decimal(z)
                    observations.append(obs)
            bound = bias+truncation
            times = shots(raw, bound)
            row = dict(case=name, degree=len(a)-1, k=k, q=q, method=m,
                       algebraic_A_lo=decimal(lo, lower=True), algebraic_A_hi=decimal(hi),
                       used_A_hi=decimal(raw), scalar_bias_hi=decimal(result["bias"]),
                       rounding_hi=decimal(result.get("rounding"), 18),
                       circuit_residual_hi=decimal(gate_error, 16),
                       application_tail_hi=decimal(truncation), total_bias_hi=decimal(bound),
                       depth_bound=depth, shots=times, copies=None if times is None else k*times,
                       query_bound=None if times is None else k*depth*times)
            if cert["kind"] == "product":
                row.update(chosen=result["choice"], cheng_status=cert["cheng"],
                           normalized_K2_lo=decimal(result["normalized_sq"][0], lower=True),
                           normalized_K2_hi=decimal(result["normalized_sq"][1]),
                           partitions=result.get("partitions", ""),
                           common_maximum=result.get("common_maximum", ""),
                           proven_optimal=result.get("optimal", ""),
                           ratio_squared_hi=decimal(result.get("ratio_sq"), 13))
                for label, vals in sorted(result["alternatives"].items()):
                    row["proposal_"+label+"_A_hi"] = decimal(vals[1])
            elif m == "effects":
                row.update(chosen=cert["method"])
            costs.append(row)
        print("verified", name, len(methods), "certificates", flush=True)
    return {"costs.csv": as_csv(costs), "states.csv": as_csv(observations) if observations else ""}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=BASE)
    ap.add_argument("--case", action="append")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    insist(not (args.case and args.write), "partial runs cannot replace the full study")
    tables = replay(args.root, args.case)
    for key, content in tables.items():
        if args.case:
            print(content)
        elif args.write:
            from tempfile import NamedTemporaryFile
            with NamedTemporaryFile("w", dir=args.root, delete=False) as out:
                out.write(content)
            Path(out.name).replace(args.root/key)
        else:
            insist((args.root/key).read_bytes() == content.encode(), key+" differs from replay")
        print(key, len(content.splitlines())-1, "data rows")


if __name__ == "__main__":
    main()
