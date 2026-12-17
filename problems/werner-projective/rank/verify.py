"""Check the rank-five bound and the factorization obstruction for Werner correlations."""

from argparse import ArgumentParser

import grid
import parameters
import project
import replay


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--only", choices=("scalars", "profiles", "cosine", "legendre"))
    opt = ap.parse_args()
    data = project.read()
    rows = parameters.read()
    parameters.comparisons(data, rows)
    if opt.only in (None, "profiles"):
        project.main()
    if opt.only in (None, "cosine"):
        grid.check(data, rows)
    if opt.only in (None, "legendre"):
        replay.check(data, rows)
    if opt.only is None:
        print("Both proofs passed. No rank-five or lower witness at 0.692004.")
        print(
            "A violation at 173/250 requires the weighted second moment below 0.1992."
        )
        print("The unrestricted case remains open.")
    else:
        print("Passed component", opt.only)


if __name__ == "__main__":
    main()
