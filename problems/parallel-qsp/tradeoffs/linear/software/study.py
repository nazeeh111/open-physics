"""Generate or verify the packaged certificate suite.

Study directories are for one writer. An interrupted write may leave a
partial file. A fresh run checks and refuses such a file instead of
overwriting it. Completed records can be resumed or independently checked.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path

import verify


def trial_list():
    for k in (3, 4, 5, 8, 16, 32):
        u = F(1, k)
        near = F(1, 2) - u ** (2 * k) / (1 + u ** (4 * k))
        for mode, delta in [
            ("exact", F(0)),
            ("fifth", F(1, 5)),
            ("near", F(49, 100)),
            ("scale", near),
        ]:
            yield f"k{k:02}-{mode}.json", k, delta
    yield "k02-half.json", 2, F(1, 2)
    yield "k64-end.json", 64, F(1)


def text(rows):
    body = ["record,width,delta_numerator,delta_denominator,method,K_lower,K_upper"]
    for name, info in rows:
        width, delta = info["width"], info["error"]
        lo, hi = verify.sqrt_interval(info["cost2"])
        body.append(
            ",".join(
                map(
                    str,
                    [
                        name,
                        width,
                        delta.numerator,
                        delta.denominator,
                        info["model"],
                        verify.fmt(lo, 12),
                        verify.fmt(hi, 12),
                    ],
                )
            )
        )
    return "\n".join(body) + "\n"


def study(folder, mode="verify"):
    root = Path(folder)
    verify.require(not root.is_symlink(), "study path may not be a symlink")
    if mode == "generate":
        root.mkdir()
    verify.require(root.is_dir(), "study directory missing")
    table = root / "values.csv"
    cases = list(trial_list())
    permitted = {name for name, _, _ in cases} | {table.name}
    for p in root.iterdir():
        verify.require(
            p.name in permitted and p.is_file() and not p.is_symlink(),
            "unexpected entry " + p.name,
        )
    records = {}
    to_do = []
    for name, k, d in cases:
        f = root / name
        if f.exists():
            records[name] = verify.check(verify.read(f), k, d)
        else:
            to_do.append((name, k, d))
    if mode == "verify":
        verify.require(not to_do and table.exists(), "incomplete study")
    if to_do:
        import make
    delayed = {}
    for name, k, d in to_do:
        f = root / name
        doc = make.create(k, d)
        records[name] = verify.check(doc, k, d)
        if table.exists():
            delayed[name] = doc
        else:
            result = make.save(f, doc)
            verify.require(result == records[name], "mismatched save")
            print("Completed", name, flush=True)
    ordered = [(name, records[name]) for name, _, _ in cases]
    expected = text(ordered).encode("ascii")

    def compare():
        with table.open("rb") as f:
            verify.require(f.read(len(expected) + 1) == expected, "altered summary")

    if table.exists():
        compare()
        for name, doc in delayed.items():
            result = make.save(root / name, doc)
            verify.require(result == records[name], "mismatched resume")
            print("Completed", name, flush=True)
    else:
        with table.open("xb") as f:
            f.write(expected)
    compare()
    return ordered


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__, allow_abbrev=False)
    cli.add_argument("folder", type=Path)
    opts = cli.add_mutually_exclusive_group()
    opts.add_argument("--generate", action="store_true", help="build in a fresh directory")
    opts.add_argument(
        "--resume", action="store_true", help="verify existing records before filling gaps"
    )
    args = cli.parse_args()
    try:
        rows = study(
            args.folder, "generate" if args.generate else "resume" if args.resume else "verify"
        )
        print("Verified", len(rows), "certificates and their interval summary.")
    except (ValueError, ArithmeticError, OSError, RecursionError) as exc:
        cli.error(str(exc))
