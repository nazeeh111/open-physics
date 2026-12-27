"""Balance ordered root angles. Save a verified product or extend a checkpoint.

A new run compares the balanced and the cyclic rules. On resume it also
compares all original assignments. Only certified bounds select the winner.
"""
import argparse
import cmath
from fractions import Fraction as Q
from math import acos, pi, prod
from pathlib import Path

from check import load, verify, root_list, individual, polynomial, target, summary
from direct import block, key, compile_factors
from poly import require, norm, save
import roots


def angle_proxies(points, k):
    n = len(points)
    q = (n+k-1)//k
    require(q > 0, "angle assignment requires a nonconstant product")
    # A multiple of q also represents the exact cosine-extremum grid.
    den = q << 34

    def proxy(pt):
        x, y, _ = pt
        if not y:
            t = acos(float(max(-1, min(1, x))))
        else:
            # Use a scaled square root to avoid products of large moduli.
            scale = max(1, abs(x), abs(y))
            z = complex(float(x/scale), float(y/scale))
            e = float(1/scale)
            b = cmath.sqrt(z-e)*cmath.sqrt(z+e)
            t = abs(cmath.phase(max((z+b, z-b), key=abs)))
        return max(0, min(den, round(den*t/pi)))

    angles = [proxy(pt) for pt in points]
    # Padding only changes the comparison. It does not add actual roots.
    angles.extend(round(Q((2*j+1)*den, 2*(q*k-n))) for j in range(q*k-n))
    return dict(den=den, angles=angles)


def proposals(data, k, count):
    angles = data["angles"]
    ids = sorted(range(len(angles)), key=angles.__getitem__)
    balanced, cyclic = ([[] for _ in range(k)] for _ in range(2))
    total = [0]*k
    for offset in range(0, len(ids), k):
        order = sorted(range(k), key=lambda i: (-total[i], i))
        for r, i in enumerate(ids[offset:offset+k]):
            total[order[r]] += angles[i]
            if i < count:
                balanced[order[r]].append(i)
                cyclic[r].append(i)
    return {name: sorted(sorted(row) for row in groups)
            for name, groups in (("angles", balanced), ("angle-stride", cyclic))}


def balance(inp, old=None, *, bits=24, root_bits=None, compact=False):
    k, q, f = target(inp)
    require(2 <= bits <= 256 and (root_bits is None or 32 <= root_bits <= 2048),
            "invalid precision")
    if compact:
        from compact import witness, group, filters
    if old is None:
        truth = witness(f, bits) if compact else norm(f, bits)[2:]
        layers = roots.isolate(f, root_bits or max(116, bits+8*q+40))
        proof = dict(kind="product", variant="exact", polynomial=f,
                     roots=layers, bins={}, norms={}, target_norm=truth,
                     response_norm=truth, bias=norm([0], bits)[2:],
                     exhaustive=False, seed=19043, samples=0)
        best, price = None, None
    else:
        report = verify(inp, old)
        require(old["kind"] == "product", "expected a direct product")
        if "angle_balance" in old:
            return old
        proof = dict(old, bins=dict(old["bins"]), norms=dict(old["norms"]))
        proof.pop("generation", None)
        f = polynomial(old["polynomial"], 2*k*q)
        best = old["choice"]
        price = report["amplitude"][1]
    points = root_list(f, proof["roots"])
    data = angle_proxies(points, k)
    proof["angle_balance"] = data
    bounds = {}

    def upper(row):
        tag = key(row)
        if tag not in bounds:
            if tag in proof["norms"]:
                bounds[tag] = individual(points, row, proof["norms"][tag])[1]
            else:
                certify = group if compact else block
                _, bounds[tag], proof["norms"][tag] = certify(points, row, bits)
        return bounds[tag]

    for name, rows in proposals(data, k, len(points)).items():
        require(name not in proof["bins"], "angle proposal name already in use")
        proof["bins"][name] = rows
        value = f[-1]*prod(upper(row) for row in rows)
        if price is None or value < price:
            best, price = name, value
    proof["choice"] = best
    if old is None or best != old["choice"]:
        rows = proof["bins"][best]
        proof["compiled"] = (filters(f, points, rows, upper) if compact
                             else compile_factors(f, points, rows))
    return proof


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("input", type=Path)
    args.add_argument("output", type=Path)
    args.add_argument("--resume", type=Path)
    args.add_argument("--compact", action="store_true",
                      help="round before norm subdivision and charge the full error")
    args.add_argument("--bits", type=int, default=24)
    args.add_argument("--root-bits", type=int)
    opts = args.parse_args()
    require(opts.input.resolve() != opts.output.resolve(), "output would replace input")
    if opts.resume:
        require(opts.resume.resolve() != opts.output.resolve(), "output would replace checkpoint")
        require(opts.root_bits is None, "checkpoint fixes root enclosures")
    inp = load(opts.input)
    old = load(opts.resume) if opts.resume else None
    proof = balance(inp, old, bits=opts.bits, root_bits=opts.root_bits, compact=opts.compact)
    result = verify(inp, proof)
    if old:
        require(result["amplitude"][1] <= verify(inp, old)["amplitude"][1],
                "certified bound increased")
    save(opts.output, proof)
    saved = verify(load(opts.input), load(opts.output))
    require(result == saved, "saved proof changed")
    print(opts.output, summary(saved))


if __name__ == "__main__":
    main()
