"""Build a reusable menu of certified binary walk programs.

With --resume all already supplied candidates are rechecked before work.
The default menu uses exact factorization, all-outcome scoring, the quadratic
matching solver where applicable, and perturbations within the input tolerance.
The winner is recomputed from the external assumptions by plan_check.py.
"""
import argparse
from fractions import Fraction as Q
from pathlib import Path
import sys

import check
import plan_check
from check import insist, load
from poly import save, add, norm, scale
import walk


def dual(q, gates, steps=256):
    """Propose positive dual weights by multiplicative design updates.

    A uniform start, a short grid, and a fixed iteration limit only affect
    sharpness. A separate verifier checks the bound on the full interval.
    """
    import numpy as np
    insist(steps > 0, "iteration budget")
    polynomials = list(plan_check.laws(gates, q))
    x = np.cos(np.linspace(0, np.pi, max(129, 32*q+1)))
    y = (1+x)/2
    rows = [walk_check_row(g, q) for g in gates["gates"]]
    values = np.array([np.polynomial.chebyshev.chebval(y, list(map(float, c))) for c in rows])
    values = np.clip(values, 1e-25, 1)
    distribution = np.ones(len(x))/len(x)
    for _ in range(steps):
        means = np.maximum(1e-25, values @ distribution)
        ratio = np.mean(values/means[:, None], axis=0)
        if float(ratio.max()) <= 1+2**-18:
            break
        distribution *= ratio
        distribution /= distribution.sum()
    weights = [Q(round((1 << 36)/float(p)), 1 << 36) for p in means]
    total = [0]
    for p, w in zip(polynomials, weights):
        total = add(total, scale(p, w))
    return dict(weights=weights, norm=norm(total, 20)[2:])


def walk_check_row(g, q):
    from walk_check import probability
    return probability(g, 2*q)


def assemble(inp, cert, gates):
    _, q, _ = check.target(inp)
    payload = dict(certificate=cert, walk=gates)
    if cert["kind"] == "product":
        payload["dual"] = dual(q, gates)
    return payload


def propose(inp, method, exhaustive, root_bits, samples):
    if method == "matching":
        from pairing import build
        cert = build(inp)
    else:
        from run import generate
        cert = generate(inp, method, exhaustive=exhaustive, root_bits=root_bits, samples=samples)
        if method != "effects" and not exhaustive:
            from improve import improve
            cert = improve(inp, cert)
    check.verify(inp, cert)
    return assemble(inp, cert, walk.program(inp, cert))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    plan_check.arguments(ap)
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--method", action="append", choices=plan_check.METHODS,
                    help="build this candidate, repeat to add more. The full saved menu is ranked")
    ap.add_argument("--exhaustive", action="store_true",
                    help="enumerate product partitions on new small candidates")
    ap.add_argument("--root-bits", type=int)
    ap.add_argument("--samples", type=int, default=40)
    args = ap.parse_args()
    src, dst = Path(args.input), Path(args.plan)
    insist(src.resolve() != dst.resolve(), "choose a different output")
    inp = load(src)
    _, q, _ = check.target(inp)
    policy = plan_check.parameters(args.eta, args.delta, args.tail)
    methods = ["effects", "exact"]
    if q == 2:
        methods.append("matching")
    if Q(inp.get("error", 0)) > 0:
        methods.extend(["carrier", "mesh"])
    if dst.exists():
        insist(args.resume, "output exists, choose --resume or a new output")
        plan = load(dst)
        plan_check.verify(inp, plan, *policy)
    else:
        plan = dict(format="pqsp-program-1", candidates={})
    pool = plan["candidates"]
    for method in args.method or methods:
        if method in pool:
            print(method, "checked existing candidate", file=sys.stderr)
            continue
        try:
            payload = propose(inp, method, args.exhaustive, args.root_bits, args.samples)
            entry = plan_check.candidate(inp, method, payload, *policy)
        except (ValueError, ArithmeticError, RuntimeError) as exc:
            if args.method:
                raise
            print("unavailable", method, str(exc), file=sys.stderr)
            continue
        pool[method] = payload
        save(dst, plan)
        print(method, "checked and saved", entry["shots"], file=sys.stderr)
    insist(pool, "no candidate could be verified")
    method, info = plan_check.verify(load(src), load(dst), *policy, args.method or ())
    for key, row in info.items():
        print(key, "depth", row["depth"], "range shots", row["range_shots"],
              "second-moment shots", row["shots"])
    if method is None:
        raise SystemExit("no candidate meets the requested error")
    print("selected", method, "shots", info[method]["shots"],
          "copies", info[method]["copies"], "walk call bound", info[method]["calls"])


if __name__ == "__main__":
    main()
