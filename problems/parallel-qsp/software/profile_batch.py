"""Verify a fixed set of type-count examples, or regenerate missing certificates."""
from argparse import ArgumentParser
from pathlib import Path

from profiles_check import check, report
from verify import read, require


CASES = [
    ("slack", 3, [[-1, 0, 5], [1, 0, 5]]),
    ("discrepancy", 2, [[2, 0, 10], ["22/9", 0, 11], [-2, 0, 19]]),
    ("complex", 7, [["-4/5", "1/50", 8], ["4/5", "1/50", 9], [0, 0, 5]]),
    ("repeated", 2, [[-1, 0, 54], [1, 0, 49], [0, "1/20", 17]]),
    ("wide", 30, [[-1, 0, 51], [1, 0, 69]]),
]


def run(folder, write=False):
    if write:
        from profiles import solve
        from solve import save
        folder.mkdir(exist_ok=True, parents=True)
    for name, k, types in CASES:
        path = folder/(name+".json")
        inputs = folder/(name+".types.json")
        if write and not inputs.exists():
            save(types, inputs)
        require(read(inputs) == types, "types differ")
        if write and not path.exists():
            result = solve(types, k)
            check(result, types, k, 24)
            save(result, path)
        saved = read(path)
        result = check(saved, types, k, 24)
        print(name, sum(item[-1] for item in types), "objects,", k, "threads,",
              len(set(map(tuple, saved["allocation"]))), "different columns")
        report(result)
        require(result["exact"], "unresolved optimum")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("directory", nargs="?", type=Path, default=Path(__file__).resolve().parents[1]/"profiles")
    p.add_argument("--write", action="store_true")
    a = p.parse_args()
    run(a.directory, a.write)
