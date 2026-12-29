"""Recompute or check compact allocation certificates for the examples.

Run without arguments to check the distributed cases, or use --make NEW_DIR
and optionally --resume to reproduce the search in a private directory.
"""

from argparse import ArgumentParser
from pathlib import Path

from counts_data import cli_limits, dump, need, read
from triangle_check import verify

HERE = Path(__file__).resolve().parent


def cases():
    tiny = {"k": 2, "q": 2, "sites": [["-1e-20", 1], [0, 2], ["1e-20", 1]]}
    for bits in (48, 96):
        yield f"close-{bits}", tiny, bits, bits == 96
    for label, radius in (("apart", "1/2"), ("paired", 1)):
        yield label, dict(k=4, q=16, sites=[[0, 60], [-1, 2], [1, 2]], radius=radius), 48, True
    yield "spare", dict(k=4, q=8, sites=[["-2/3", 11], ["3/5", 8]]), 48, True
    for power in (3, 12, 32, 128):
        q = 10**power
        for cap, label in ((1, "one"), (q // 4, "quarter"), (None, "free")):
            p = dict(
                k=q,
                q=q,
                sites=[[0, q * q // 2], ["1/" + str(q), (q - 1) * q // 2], [-1, q // 2]],
            )
            if cap is not None:
                p["radius"] = cap
            yield f"{label}-{power}", p, 48, True
        if power <= 32:
            p = dict(k=2, q=q, quadratics=[["1/4", "1/7", q], ["-1/5", "1/2", q - 1], [-1, 1]])
            yield f"complex-{power}", p, 48, True


def audit(name, problem, proof, bits, expected):
    """Use the standalone reader. Exact status and proof precision both matter."""
    result = verify(problem, proof, bits=bits, exact=expected)
    need(proof["bits"] == bits and result["exact_choice"] == expected, name)
    rows = result["rows"]
    need(sum(row["times"] for row in rows) == problem["k"], "wrong multiplicity")
    key = "quadratics" if "quadratics" in problem else "sites"
    for i, site in enumerate(problem[key]):
        need(sum(row["times"] * row["counts"][i] for row in rows) == site[-1], "lost root")
    cost = result["log_K"]
    a, b = cost["minimum"]
    den = 1 << cost["denominator_power"]
    need(0 <= a <= b and (b - a) << bits <= den, "cost too uncertain")
    need(result["row_norms"] <= 6 and len(rows) <= 3, "large proof")
    if name.startswith("free-") or name == "close-96":
        need(a == b == 0 and result["criterion"] == "unit", "missing exact unit proof")
    if name.startswith("close-"):
        expected_rows = [(0, 2, 0), (1, 0, 1)] if expected else [(1, 1, 0), (0, 1, 1)]
        need(
            sorted(tuple(row["counts"]) for row in rows) == sorted(expected_rows),
            "wrong near tie",
        )
    if name == "paired":
        need(
            sorted((row["times"], row["counts"]) for row in rows)
            == [(2, [14, 1, 1]), (2, [16, 0, 0])],
            "wrong pairing",
        )
    if name == "apart":
        need(
            sorted((row["times"], row["counts"]) for row in rows)
            == [(2, [15, 0, 1]), (2, [15, 1, 0])],
            "wrong separate table",
        )
    return dict(
        status=result["criterion"],
        reader_rows=result["row_norms"],
        proof_bytes=len(dump(proof).encode()),
        lower=a,
        upper=b,
        denominator_power=cost["denominator_power"],
    )


def run_cases(folder, make, resume=False):
    if make:
        from triangle import Journal, solve

        folder.mkdir(exist_ok=resume)
    need(folder.is_dir() and not folder.is_symlink(), "expected a case directory")
    for name, problem, bits, expected in cases():
        target = folder / (name + ".json")
        stats = {}
        if make:
            journal = Journal(target, problem, resume, None, bits)
            previous = read(target) if journal.previous is not None else None
            solve(problem, bits, previous=previous, save=journal.save, stats=stats)
            journal.unchanged()
        proof = read(target)
        record = audit(name, problem, proof, bits, expected)
        if make:
            record["new_work"] = stats
        print(name, dump(record), end="", flush=True)


def main():
    cli_limits()
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--make", type=Path, metavar="NEW_DIR")
    mode.add_argument("--check", type=Path, metavar="DIR")
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    if args.resume and not args.make:
        parser.error("--resume requires --make")
    run_cases(
        args.make or args.check or HERE.parent / "cases" / "walk", bool(args.make), args.resume
    )


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        raise SystemExit(str(error)) from error
