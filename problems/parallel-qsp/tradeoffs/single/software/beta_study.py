"""Build and verify the standard beta-filter cases sequentially."""

from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path

import beta_check
import beta_solve

CASES = (
    (2, 16),
    *((4, q) for q in (2, 3, 4, 8, 12, 16, 32, 64, 128)),
    (8, 16),
    (16, 16),
    (32, 16),
)


def build(directory, resume=False):
    root = Path(directory)
    if root.is_symlink():
        raise ValueError("use a regular directory for the study")
    root.mkdir(exist_ok=resume)
    files = {f"k{k:02d}-q{q:03d}.json": (k, q) for k, q in CASES}
    for current in root.iterdir():
        if (
            (current.name not in files and current.name != "results.csv")
            or current.is_symlink()
            or not current.is_file()
        ):
            raise ValueError(f"unexpected study entry {current.name}")

    def checked(path, expected):
        try:
            return beta_check.verify(beta_check.read(path), expected)
        except ValueError as exc:
            raise ValueError(f"{path.name} failed verification: {exc}") from exc

    def publish(path, obj, expected, rows):
        beta_solve.save(path, obj)
        if checked(path, expected) != rows:
            raise ValueError(f"{path.name} changed after writing")
        print(f"Checked {path.name}", flush=True)

    def compare(path, table):
        with path.open("rb") as stream:
            if stream.read(len(table) + 1) != table:
                raise ValueError("existing results.csv does not match the certificates")

    reports, pending = [], []
    for name, (k, q) in files.items():
        path = root / name
        expected = {"k": k, "q": q, "eta": Fraction(1, 100), "delta": Fraction(1, 20)}
        if path.exists():
            reports.extend(checked(path, expected))
            print(f"Checked {name}", flush=True)
        else:
            pending.append((path, expected))
    ledger = root / "results.csv"
    saved = ledger.exists()
    # Preserve progress as each new case completes. With an existing CSV,
    # validate that entire summary before writing any missing case.
    delayed = []
    for path, expected in pending:
        obj = beta_solve.generate(**expected)
        rows = beta_check.verify(obj, expected)
        reports.extend(rows)
        if saved:
            delayed.append((path, obj, expected, rows))
        else:
            publish(path, obj, expected, rows)
    table = beta_check.table(reports).encode("ascii")
    if saved:
        compare(ledger, table)
        for args in delayed:
            publish(*args)
    else:
        with ledger.open("xb") as output:
            output.write(table)
    compare(ledger, table)
    print(f"Verified all {len(reports)} rows in {ledger}.")


def main():
    cli = ArgumentParser(description=__doc__, allow_abbrev=False)
    cli.add_argument("directory", help="new study directory")
    cli.add_argument(
        "--resume",
        action="store_true",
        help="recheck earlier results before filling missing files",
    )
    args = cli.parse_args()
    try:
        build(args.directory, args.resume)
    except (ArithmeticError, OSError, RecursionError, ValueError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
