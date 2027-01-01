"""Reproduce endpoint-ratio splits for spectral heat filters using only Python."""
from argparse import ArgumentParser
from csv import DictWriter
from fractions import Fraction as Q
from io import StringIO
from math import ceil, comb, isqrt, prod
from pathlib import Path
import json

from ratio_check import evaluate, read, require, rows, verify


def temperature(m):
    """m reciprocal pairs, two distinct roots per pair, rational squared heights."""
    require(m % 2 == 1 and 7 <= m <= 127, "study range")
    out = []
    for i in range(m):
        w = 1+2*((3*i+2) % 7)
        r = Q(13, 12)**w * (1+Q(i+1, 2**24))
        a = (r-1)/(r+1)
        for u in (-a, a):
            out.append([str(u), str(1-a*a), 1])
    return {"k": 2, "types": out}


def number(q, root=False, up=False, digits=10):
    scale = 10**digits
    a = q*scale**(2 if root else 1)
    z = a.numerator//a.denominator
    if root:
        z = isqrt(z)
    if up and (z*z if root else z) != a:
        z += 1
    return f"{z//scale}.{z%scale:0{digits}d}"


def analyze(m, doc, proof):
    require(doc == temperature(m), "parameters")
    data = rows(doc)
    # With t=1-x^2 a normalized pair equals 1-t+c*t^2.
    # The exponential comparison only uses rational constants.
    cset = []
    ratios = []
    for (a, h, n), (b, j, k) in zip(data[::2], data[1::2], strict=True):
        require(b == -a and h == j == 1-a*a and n == k == 1 and 0 < b <= Q(1, 2),
                "unit-circle pair")
        c = 1/(4*h)
        require(Q(1,4) <= c <= Q(1,3) and 1-2*c >= 0, "mixture coefficients")
        require(c * (2-2*b)*(2+2*b) == 1, "endpoint normalization")
        # Check the quadratic in x^2 against the actual two input columns.
        require(c*(2*(h-b*b)) == 1-2*c and c*(h+b*b)**2 == c, "packet identity")
        cset.append(c)
        ratios.append((1+b)/(1-b))
    ratios.sort()
    gap = prod(ratios[:m//2+1])/prod(ratios[m//2+1:])
    require(gap < 1, "the separated-count comparison should be inconclusive")
    result = verify(doc, proof)
    k2 = result["upper_squared"]
    require(result["exact"] and k2 > 1 and len(cset) == m, "nontrivial optimum")
    idx = sorted(range(len(data)), key=lambda i: data[i][0])
    take = [0]*len(data)
    for i in idx[::2]:
        take[i] = 1
    alt = evaluate(data, take)
    require(alt >= k2, "alternative")
    # e^2 > 7 and log(40) < 3.689 imply safe rounded constants.
    bias = Q(m, 7*(m-1)**2)
    return {"pairs": m, "response_degree": 4*m, "distinct_roots": 2*m,
            "complement_classes": comb(2*m,m)//2,
            "K_lo": number(k2, root=True), "K_hi": number(k2, root=True, up=True),
            "cyclic_K_lo": number(alt, root=True), "cyclic_K_hi": number(alt, root=True, up=True),
            "direct_trials": ceil(73780*k2*k2), "cyclic_trials": ceil(73780*alt*alt),
            "mixture_trials": 73780, "bias_hi": number(bias, up=True),
            "buckets": result["buckets"], "peak_states": result["peak_states"],
            "transitions": result["transitions"]}


def suite(folder, make):
    if make:
        from ratio_split import write_checked
        folder.mkdir(exist_ok=True, parents=True)
    report = []
    for m in (7, 15, 31, 63):
        f = folder/f"pair-{m}.json"
        p = folder/f"pair-{m}.proof.json"
        if make and not f.exists():
            with f.open("x", encoding="utf-8") as stream:
                stream.write(json.dumps(temperature(m), separators=(",", ":"))+"\n")
        doc = read(f)
        require(doc == temperature(m), "existing input differs")
        if make:
            write_checked(doc, p, ["13/12"], resume=p.exists())
        r = analyze(m, doc, read(p))
        report.append(r)
        print(m, r["K_lo"], r["direct_trials"], r["peak_states"], flush=True)
    buf = StringIO()
    w = DictWriter(buf, fieldnames=list(report[0]), lineterminator="\n")
    w.writeheader()
    w.writerows(report)
    csv = folder/"summary.csv"
    if make and not csv.exists():
        with csv.open("x", encoding="utf-8", newline="") as stream:
            stream.write(buf.getvalue())
    require(csv.read_bytes() == buf.getvalue().encode(), "table mismatch")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--build", action="store_true")
    args = parser.parse_args()
    suite(args.folder, args.build)
