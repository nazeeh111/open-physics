"""Exact paired heat filters, a two-count proof and a same-depth positive mixture."""
from argparse import ArgumentParser
from csv import DictWriter
from fractions import Fraction as F
from io import StringIO
from math import ceil, prod
from pathlib import Path
import json

from lift_check import decimal, fingerprint, need, parse, read, verify


def heat(m, drift):
    need(m >= 7 and m % 2 == 1 and drift in (1, 28), "filter parameters")
    table = []
    for j in range(m):
        c = F(1, 16)+F(j+1, 64*m)
        delta = F(1, 4)+F(drift*(2*j+1-m), 64*m*m)
        a = (1+c)*delta/2
        h = c-a*a
        table.extend([[str(-a), str(h), 1], [str(a), str(h), 1]])
    return {"k": 2, "types": table}


def heat_cost(doc, proof, case, drift):
    """Independent formula for the paired lower bound and an exponential error bound."""
    z = parse(doc)
    m = len(z)//2
    need(fingerprint(doc) == fingerprint(heat(m, drift)), "unexpected heat coefficients")
    need(proof["geometry"]["theta"] == "3/5", "expected the 3/5 clearance test")
    r, d, e = [], [], []
    prev = F(0)
    for first, second in zip(z[::2], z[1::2], strict=True):
        a, h, count = second
        need(first == (-a, h, 1) and count == 1 and prev < a and h >= a*a,
             "paired response with nonnegative even coefficients")
        prev = a
        c = a*a+h
        denominator = 1+2*(h-a*a)+c*c
        need(denominator == ((1+a)**2+h)*((1-a)**2+h), "quadratic identity")
        r.append(((1+a)**2+h)/((1-a)**2+h))
        d.append((2+2*(h-a*a))/denominator)
        e.append(1/denominator)
    need(r == sorted(r) and min(r) > 1 and m % 2 == 1, "increasing ratios")
    p = prod(r[:m//2+1])/prod(r[m//2+1:])
    need(p > 1, "separated middle assignments")
    out = verify(doc, proof, exact=True, require_sector=True)
    need(out["lo"] == out["hi"] == p, "ratio comparison")
    need(out["leaves"] == out["cuts"] == 2, "expected just two cuts")
    # In increasing order of real part the negative sites run in reverse.
    cyclic = prod(r[::2])/prod(r[1::2])
    cyclic = max(cyclic, 1/cyclic)
    need(p <= cyclic, "cyclic lower than optimum")
    # For u=1-x^2 the j-th normalized pair is 1-d_j u+e_j u^2.
    # On u<=s, telescope against exp(-d_j u). Use exp(2)>7.
    tau = sum(d)
    C = max(max(e), max(dd*dd/2-ee for dd, ee in zip(d, e, strict=True)))
    avg_lower = F(int(tau*1000000/m), 1000000)
    errors = []
    for j in range(1, 17):
        s = F(j, 32)
        rate = min(d)-s*max(e)
        need(rate > 0 and min(dd-2*ee for dd, ee in zip(d, e, strict=True)) >= 0,
             "decreasing in the deficit")
        near = 4*m*C/(7*(m-1)**2*rate**2)
        # exp(-s tau) <= (1+s tau/m)^(-m), and each pair decreases.
        far = max(1/(1+s*avg_lower),
                  max(1-dd*s+ee*s*s for dd, ee in zip(d, e, strict=True)))**m
        errors.append((max(near, far), j))
    err, j = min(errors)
    return {"case": case, "m": m, "drift": drift, "types": len(z), "degree": 4*m,
            "tau_lo": decimal(tau, digits=7), "tau_hi": decimal(tau, True, digits=7),
            "split_32": j, "uniform_error": decimal(err, True, digits=10),
            "K_lo": decimal(p, root=True), "K_hi": decimal(p, True, True),
            "cyclic_K_lo": decimal(cyclic, root=True), "cyclic_K_hi": decimal(cyclic, True, True),
            "trial_rule": out["trials"], "cyclic_rule": ceil(73780*cyclic**2),
            "mixture_rule": 73780, "leaves": out["leaves"]}


def fixtures():
    for m in (7, 15, 31, 63, 127, 255, 511, 1023):
        for drift in (1, 28):
            yield "heat-"+str(m)+"-"+str(drift), m, drift


def suite(base, build=False):
    log = []
    pairs = []
    for case, m, drift in fixtures():
        doc = heat(m, drift)
        path = base/(case+".json")
        cert = base/(case+".proof.json")
        if build:
            from lift_split import run
            base.mkdir(exist_ok=True, parents=True)
            if not path.exists():
                with path.open("x", encoding="utf-8") as s:
                    s.write(json.dumps(doc, separators=(",", ":"))+"\n")
            need(fingerprint(read(path)) == fingerprint(doc), "unexpected prior input")
            if not cert.exists():
                run(path, cert, F(3, 5))
        actual = read(path)
        need(fingerprint(doc) == fingerprint(actual), "wrong heat input")
        row = heat_cost(actual, read(cert), case, drift)
        log.append(row)
        pairs.extend([path.name, cert.name])
        print(case, row["K_lo"], row["uniform_error"], row["trial_rule"], flush=True)
    out = StringIO()
    w = DictWriter(out, fieldnames=list(log[0]), lineterminator="\n")
    w.writeheader()
    w.writerows(log)
    path = base/"heat.csv"
    if build and not path.exists():
        with path.open("x", encoding="utf-8") as s:
            s.write(out.getvalue())
    need(path.read_bytes() == out.getvalue().encode(), "recorded results differ")
    need(sorted(p.name for p in base.iterdir()) == sorted(pairs+["heat.csv"]), "unexpected files")
    return log


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("folder", type=Path)
    p.add_argument("--build", action="store_true")
    a = p.parse_args()
    suite(a.folder, a.build)
