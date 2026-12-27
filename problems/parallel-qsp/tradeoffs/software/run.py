"""Command line interface for one certificate. See README.md for input examples."""
import argparse
from pathlib import Path
import json
import check
from poly import parse, read, save, number, require
import direct
from outcomes import compile_plan, square_plan
from compare import appendix


def generate(inp, method="exact", bits=24, exhaustive=False, seed=19043, samples=40,
             root_bits=None):
    k, q, a = parse(inp)
    require(2 <= bits <= 256 and samples >= 0, "invalid precision or sample count")
    require(root_bits is None or 32 <= root_bits <= 2048, "invalid root precision")
    if method == "effects":
        cert = compile_plan(a, k, q, bits)
    elif method == "squares":
        cert = square_plan(a, k, q, bits)
    elif method == "appendix":
        cert = appendix(a, k)
        require(cert is not None, "Appendix baseline requires an even polynomial")
    else:
        require(method in ("exact", "carrier", "mesh"), "unknown method")
        cert = direct.solve(a, k, q, bits, number(inp.get("error", 0)), method,
                            exhaustive, seed, samples, root_bits)
    return cert


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input")
    ap.add_argument("output")
    ap.add_argument("--method", choices=("exact", "carrier", "mesh", "effects", "squares",
                                         "appendix"), default="exact")
    ap.add_argument("--bits", type=int, default=24)
    ap.add_argument("--root-bits", type=int)
    ap.add_argument("--exhaustive", action="store_true")
    ap.add_argument("--seed", type=int, default=19043)
    ap.add_argument("--samples", type=int, default=40)
    args = ap.parse_args()
    require(Path(args.input).resolve() != Path(args.output).resolve(), "output equals input")
    inp = read(args.input)
    proof = generate(inp, args.method, args.bits, args.exhaustive, args.seed, args.samples,
                     args.root_bits)
    check.verify(inp, proof)
    save(args.output, proof)
    result = check.verify(check.load(args.input), check.load(args.output))
    print(json.dumps(check.summary(result), indent=2))


if __name__ == "__main__":
    main()

