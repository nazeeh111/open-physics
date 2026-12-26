#!/usr/bin/env python3
"""Compare the 18 additional two-thread filters on exactly the same raw observable."""
from argparse import ArgumentParser
import csv
from fractions import Fraction as Q
import io
from math import comb, factorial
from pathlib import Path

import basis
from basis_check import identity, verify_lp
from bench import key
from join_batch import LARGER
from replay import bias_check, decimal, interval, shots
from reserve_batch import instance
from serial import serial_bound, serial_chebyshev
from solve import save
from verify import read, require
from charges import direct as charge_direct


def target(case):
    p, error = instance(case)
    name, d, k, b = case
    require(k==2 and len(p)==2*d+1 and p[-1]>0,"wrong target degree or width")
    if name == "sin":
        # Independently recover every coefficient from pairs of odd terms.
        require(p[0] == 0 and not any(p[1::2]), "bad parity")
        for i in range(1, d+1):
            pairs = sum(comb(2*i, j) for j in range(1, 2*i, 2) if j <= d and 2*i-j <= d)
            require(p[2*i] == Q((-1)**(i-1)*b**(2*i)*pairs, factorial(2*i)),
                    "sine square coefficients")
        r = Q(b**(d+2), factorial(d+2))
        require(error == 2*r+r*r, "sine error")
    else:
        require(error == bias_check(case, p), "bias bound")
    return p, error


def compare(case, path, build):
    name = key(case)
    p, error = target(case)
    _, d, k, _ = case
    m = (d+1)//2
    # The degree cap is not always a valid query depth. Check
    # the exact orientation, or use the certified composition.
    direct, costs, raw, source = charge_direct(case,p,path,build)
    require(k==2,"width")
    row = dict(case=name, degree=2*d, bias_bound=decimal(error), degree_cap=m,
               allocation_depth=max(raw), direct_source=source,
               direct_depth=max(costs), direct_per_run=sum(costs))
    interval(row, "direct_A", direct)
    interval(row, "direct_W", tuple((1+max(costs))*a*a for a in direct))
    row.update(direct_runs=shots(direct[1]), direct_copies=2*shots(direct[1]),
               direct_queries=sum(costs)*shots(direct[1]))
    serial, offset, serial_depth = serial_bound(p, 2)
    require(not offset and serial_depth == 2*d+1, "serial objective")
    interval(row, "serial_A", serial)
    interval(row, "serial_W", tuple((1+serial_depth)*a*a for a in serial))
    row.update(serial_depth=serial_depth, serial_runs=shots(serial[1]))
    _, amp, paid = serial_chebyshev(p, 2)
    row["serial_cheb_A"] = decimal(amp)
    interval(row, "serial_cheb_W", paid)
    for tag, routine in (("appendix",basis.appendix), ("reflection",basis.reflect)):
        _, value, used = identity(p, 2, list(routine(p,2).items()))
        row[tag+"_depth"] = used
        row[tag+"_A"] = decimal(value)
        row[tag+"_runs"] = shots(value)
        require(used <= (d//2+1 if tag=="appendix" else m), "decomposition depth")
    result_path = path/"basis"/(name+".lp.json")
    proofs = read(result_path) if result_path.exists() else {}
    for h, prefix in ((m, "cap"),(2*m, "wide")):
        for weighted in (False,True):
            label = f"{h}-{int(weighted)}"
            new = label not in proofs
            if build and new:
                proofs[label] = basis.certificate(p, 2, h, weighted)
            val, actual, count = verify_lp(p, 2, h, weighted, proofs[label])
            if new:
                save(proofs,result_path)
            if weighted:
                interval(row, prefix+"_W", val)
                row[prefix+"_W_depth"] = actual
                require(row[prefix+"_words"] == count, "word count")
            else:
                require(val[0] == val[1] and val[0] >= abs(p[0])+abs(sum(p)-p[0]),
                        "unweighted support")
                interval(row, prefix+"_A", val)
                row[prefix+"_words"] = count
                row[prefix+"_A_depth"] = actual
                row[prefix+"_runs"] = shots(val[1])
                row[prefix+"_copies"] = 2*shots(val[1])
    return row


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("folder", type=Path)
    cli.add_argument("--build",action="store_true")
    cli.add_argument("--only")
    cli.add_argument("--output",type=Path,help="write or compare a separate resource table")
    a = cli.parse_args()
    root = Path(__file__).resolve().parent.parent
    cases = [tuple(c) for c in read(root/"reserves"/"validation-cases.json")]+list(LARGER)
    if a.build:
        (a.folder/"basis").mkdir(exist_ok=True)
    rows = []
    for case in cases:
        if a.only and a.only != key(case):
            continue
        print("begin",key(case),flush=True)
        row = compare(case,a.folder,a.build)
        print("checked",key(case),row["direct_runs"],row["wide_runs"],row["serial_runs"],
              flush=True)
        rows.append(row)
    require(rows,"no such case")
    if not a.only:
        out = io.StringIO()
        w = csv.DictWriter(out,list(rows[0]),lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
        path = a.output or (a.folder/"resources.csv")
        if a.build:
            path.write_bytes(out.getvalue().encode())
        require(path.read_bytes() == out.getvalue().encode(),"stale resource table")


if __name__ == "__main__":
    main()
