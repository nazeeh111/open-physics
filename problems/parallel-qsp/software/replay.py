#!/usr/bin/env python3
"""Recheck all experiments and regenerate directed decimal tables. Standard library."""
import argparse
import csv
import io
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction as Q
from math import ceil, comb, factorial, prod
from pathlib import Path

from algebra import evaluate
from basis import appendix, reflect
from serial import serial_bound, serial_chebyshev
from synthesize import build, SHRINK, LIMIT
from rotations import certify as certify_gates
from export import export_solution
from responses import inspect
from solve import save
from norms import Domain
from search import Proposals, canonical
from basis_check import identity, packing, square, verify_lp
from bench import suite, key
from cases import bias, entropy, transform
from verify import certify_layers, check, read, require

HERE = Path(__file__).resolve().parent
SPECTRA = {"2:1": [Q(2, 3), Q(1, 3)], "1:1": [Q(1, 2)]*2, "1:1:1": [Q(1, 3)]*3}


def decimal(x, upper=True):
    require(type(x) in (Q, int), "numeric display input must be exact")
    c = Context(prec=13, rounding=ROUND_CEILING if upper else ROUND_FLOOR)
    return str(c.divide(Decimal(x.numerator), Decimal(x.denominator)))


def interval(out, name, bounds):
    lo, hi = bounds
    require(lo <= hi, "backwards interval")
    out[name+"_lo"], out[name+"_hi"] = decimal(lo, False), decimal(hi)


def shots(amplitude):
    # P(|sample mean - mean| >= 1/100) <= 2 exp(-N*eps^2/(2 A^2)).
    return ceil(2*Q(3689, 1000)*10000*amplitude**2)


def bias_check(case, poly):
    """Additional recurrence tests independent of the case generator's formulas."""
    name, d, k, a = case
    if name == "moment":
        require([0]*k+poly == [0]*8+list(map(Q, transform("gauss", 8, 2, 1))),
                "thread sweep changed the observable")
    if name == "entropy":
        # Convert R to u=1-x^2 and verify the triangular coefficient recurrence.
        r = [sum(Q(poly[2*j])*comb(j, i)*(-1)**i for j in range(i, d+1))
             for i in range(d+1)]+[Q(0)]
        c = entropy(d, k)[0]
        require(r[0] == c, "linear entropy offset")
        b = Q(1)
        for j in range(d+1):
            if k == 2:
                require(2*(j+1)*r[j+1] == (2*j+1)*r[j]-b, "two-thread expansion")
                b *= Q(2*j+1, 2*j+2)
            else:
                require(r[j]-r[j+1] == Q(1, 2*(j+1)), "three-thread expansion")
    if name == "gauss":
        require(poly[0] == 1 and all((i+1)*poly[2*i+2] == -a*poly[2*i]
                                     for i in range(d)), "exponential series")
    if name == "lorentz":
        for j in range(d+2):
            expected = int(j == 0)-(-1)**j*comb(d+1, j)*Q(a, a+1)**(d+1)
            actual = (poly[2*j] if j <= d else 0)+(a*poly[2*j-2] if j else 0)
            require(actual == expected, "Lorentzian error identity")
    if name == "cos":
        for i in range(d+1):
            pairs = sum(comb(2*i, 2*j) for j in range(i+1) if max(i-j, j) <= d//2)
            require(poly[2*i] == Q((-a*a)**i*pairs, factorial(2*i)), "cosine square")
    return bias(*case)


def assign(word, k):
    """First exact minimum-depth packing, descending letters and ascending bin indices."""
    depth = packing(word, k)
    groups = [[] for _ in range(k)]

    def place(i):
        if i < 0:
            return True
        seen = set()
        for g in groups:
            n = sum(g)
            if n+word[i] <= depth and n not in seen:
                seen.add(n)
                g.append(word[i])
                if place(i-1):
                    return True
                g.pop()
        return False

    require(place(len(word)-1), "packing witness")
    return groups


def state_rows(case, record, p, report, support, amp_lp, depth):
    name, d, k, param = case
    B, z = certify_layers(p, record["roots"])
    best = record["job"]["best"]
    c = entropy(d, k)[0] if name == "entropy" else None
    for label, spectrum in SPECTRA.items():
        require(sum(spectrum) == 1 and min(spectrum) >= Q(1, 3), "state or cutoff")
        signal = sum(x**k*evaluate(p, x) for x in spectrum)
        estimate = signal if c is None else c-signal
        row = dict(case=key(case), spectrum=label, approximation=str(estimate))
        interval(row, "target", (estimate-bias(*case), estimate+bias(*case)))

        def q(i, x, side):
            a, b = z[i]
            # An exact zero can make both maxima integers. Keep division rational.
            return Q(max(0, abs(B*x-a)+side*4)**2+max(0, b+side*4)**2, B*B)

        def second(side):
            mass = p[-1]*prod(sum(x*prod(q(i, x, side) for i in g)
                                  for x in spectrum) for g in best["bins"])
            amp = report["amplitude"][int(side > 0)]
            return amp*mass

        lo, hi = second(-1), second(1)
        require(signal >= 0 and signal**2 <= hi, "inconsistent direct measurement")
        interval(row, "selected_variance", (max(0, lo-signal**2), hi-signal**2))
        lp_mass = lp_mean = 0
        for w, coeff in support.items():
            buckets = assign(w, k)
            values = [[prod(evaluate(square(i), x) for i in g) for g in buckets]
                      for x in spectrum]
            mass = prod(sum(x*v[j] for x, v in zip(spectrum, values)) for j in range(k))
            mean = sum(x**k*prod(v) for x, v in zip(spectrum, values))
            require(0 <= mean <= mass <= 1 and max(map(sum, buckets)) <= depth,
                    "inconsistent ideal sign-test distribution")
            lp_mass += abs(coeff)*mass
            lp_mean += coeff*mean
        require(signal == lp_mean, "direct and basis means disagree")
        variance = amp_lp*lp_mass-signal**2
        require(variance >= 0, "negative variance")
        interval(row, "basis_variance", (variance, variance))
        yield row


def check_case(path, case, *, responses=None, write=False):
    name, d, k, param = case
    p = list(map(Q, transform(*case)))
    record = read(path/(key(case)+".json"))
    comparison = read(path/(key(case)+".lp.json"))
    rep = check(record, p, k, complete=True)
    job = record["job"]
    require((job["sample"], job["seed"], job["pool"]["gap"]) == (1024, 20261105, 24),
            "sample protocol mismatch")
    gap = 32 if case == ("entropy", 24, 3, 0) else 24
    require((job["gap"], job["accuracy"]) == (gap, 36), "benchmark tolerance mismatch")
    # Provenance replay is separate from the solver-independent bound checker.
    data = Domain(record["roots"], job["accuracy"])
    plan = Proposals(data, k)
    candidates = plan.candidates(job["sample"], job["seed"])
    for method, part in candidates.items():
        require(canonical(part) == canonical(job["baselines"][method]["bins"]),
                "baseline label mismatch: "+method)
    m = (d+k-1)//k
    beta = bias_check(case, p)
    require(rep["winner_proved"], "could not prove the exact minimizing partition")
    export = export_solution(record, rep)
    scale, error = inspect(p, k, export)
    if responses is not None:
        target = responses/(key(case)+".json")
        if write:
            save(export, target)
        require(read(target) == export, "response changed on disk")
    if responses is not None:
        gates = path/"circuits"/target.name
        if write and not gates.exists():
            save(build(export), gates)
        seq = read(gates)
    else:
        seq = build(export)
    require(Q(seq["shrink"]) == SHRINK, "incorrect benchmark shrink")
    realized, errs, synthesis, implemented = certify_gates(p, k, export, seq)
    worst = max(errs)
    require(worst < LIMIT, "insufficient gate accuracy")
    depth = export["depth"]
    row = dict(case=key(case), degree=2*d, k=k, cap=m, certified_by=rep["status"],
               exact_winner=int(rep["winner_proved"]), common_peak=int(rep["common_maximum"]),
               nodes=rep["nodes"], survivor_bins=rep["survivors"] or 0,
               trace_bias_bound=decimal(beta), direct_depth_bound=depth)
    interval(row, "norm_R", rep["unnormalized"])
    interval(row, "opt_K2", rep["optimal_squared"])
    interval(row, "witness_K2", rep["achieved_squared"])
    for method in ("sorted", "stride", "tree", "sample", "exchange", "pool"):
        interval(row, method+"_K2", rep["baselines"][method])
    interval(row, "direct_A", rep["amplitude"])
    row["center_uniform_error"] = decimal(error)
    row["center_amplitude"] = decimal(scale)
    row["rotation_error"] = decimal(worst)
    row["synthesis_bias"] = decimal(synthesis)
    row["implemented_error"] = decimal(implemented)
    row["total_bias"] = decimal(implemented+beta)
    row["implemented_amplitude"] = decimal(realized)
    row["su2_gates"] = export["queries"]+k
    row["direct_shots"] = shots(realized)
    row["direct_copies"] = k*row["direct_shots"]
    row["direct_net_upper"] = decimal((1+depth)*realized**2)
    row["direct_query_upper"] = export["queries"]*row["direct_shots"]
    sb, offset, serial_depth = serial_bound(p, k)
    interval(row, "serial_A", sb)
    row.update(serial_offset=decimal(offset), serial_depth=serial_depth,
               serial_shots=shots(sb[1]), serial_net_upper=decimal((1+serial_depth)*sb[1]**2))
    offset, scale, prices = serial_chebyshev(p, k)
    row.update(cheb_offset=decimal(offset), cheb_serial_A=decimal(scale),
               cheb_serial_shots=shots(scale))
    interval(row, "cheb_serial_net", prices)
    tile, value, height = identity(p, k, list(reflect(p, k).items()))
    require(height <= m and all(len(x) <= k for x in tile), "reflection construction")
    row.update(reflect_A=decimal(value), reflect_depth=height, reflect_shots=shots(value))
    support, app, app_depth = identity(p, k, comparison["appendix"])
    require(support == appendix(p, k), "wrong Appendix E decomposition")
    require(app_depth <= d//k+k-1, "basis recursion depth")
    row.update(appendix_A=decimal(app), appendix_depth=app_depth, appendix_shots=shots(app))
    rows = []
    for h in (m, 2*m):
        pre = "cap" if h == m else "wide"
        cert = comparison[f"{h}-0"]
        price, used, count = verify_lp(p, k, h, False, cert)
        weighted, hcost, size = verify_lp(p, k, h, True, comparison[f"{h}-1"])
        require(size == count, "dictionary mismatch")
        row[pre+"_words"] = count
        row[pre+"_A"] = decimal(price[0])
        row[pre+"_A_depth"] = used
        row[pre+"_shots"] = shots(price[0])
        row[pre+"_copies"] = k*shots(price[0])
        row[pre+"_net_depth"] = hcost
        interval(row, pre+"_net", weighted)
        endpoint = abs(p[0])+abs(sum(p)-p[0])
        require(price[0] >= endpoint and price[0] <= value, "independent basis inequalities")
        row[pre+"_endpoint_tight"] = int(price[0] == endpoint)
        if h == 2*m:
            w, amp, max_depth = identity(p, k, cert["coefficients"])
            rows = list(state_rows(case, record, p, rep, w, amp, max_depth))
    return row, rows


def table(rows):
    out = io.StringIO()
    w = csv.DictWriter(out, fieldnames=list(rows[0]), lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
    return out.getvalue()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("directory", nargs="?", type=Path, default=HERE.parent/"results")
    ap.add_argument("--write", action="store_true", help="regenerate derived CSVs after checking")
    args = ap.parse_args()
    require(sum(Q(3689, 1000)**i/factorial(i) for i in range(23)) > 40, "log bound")
    rows, states = [], []
    responses = args.directory/"responses"
    if args.write:
        responses.mkdir(exist_ok=True)
        (args.directory/"circuits").mkdir(exist_ok=True)
    for spec in suite():
        row, tests = check_case(args.directory, spec, responses=responses, write=args.write)
        rows.append(row)
        states.extend(tests)
        print(row["case"], row["certified_by"], row["opt_K2_lo"], row["opt_K2_hi"],
              "A", row["direct_A_hi"], row["cap_A"], row["wide_A"], flush=True)
    for name, contents in [("costs.csv", table(rows)), ("states.csv", table(states))]:
        path = args.directory/name
        if args.write:
            path.write_bytes(contents.encode())
        require(path.read_bytes() == contents.encode(), "stale output "+name)
    print(len(rows), "direct certificates,", 4*len(rows), "dual certificates,",
          len(states), "spectral tests")


if __name__ == "__main__":
    main()
