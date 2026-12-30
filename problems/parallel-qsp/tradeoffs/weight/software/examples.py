"""Build small, verifiable common-weight cases. Run --save in a new directory."""

import json
from argparse import ArgumentParser
from pathlib import Path

from common import solve

CASES = {
    "quadratic": (["-7/9", "7/9"], "9/16", 256),
    "doubled": (["-3/4", "-3/4", "3/4", "3/4"], "80", 128),
    "filter": (["-1", "0", "0", "1"], "12", 256),
    "remote": (["-1", "0", "1", "2"], "12", 256),
    "six": (["-1", "-2/3", "0", "0", "1/2", "1"], "4", 256),
}


def main():
    p = ArgumentParser()
    p.add_argument("--save", type=Path)
    args = p.parse_args()
    if args.save:
        args.save.mkdir()
    for name, case in CASES.items():
        result = solve(*case)
        print(name, json.dumps(result["summary"]), flush=True)
        if args.save:
            f = args.save / (name + ".json")
            with f.open("x", encoding="utf-8") as stream:
                stream.write(json.dumps(result, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
