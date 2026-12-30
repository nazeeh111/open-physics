"""Replay the full two- and three-site study with the standard library."""

import subprocess
import sys
from pathlib import Path


def main():
    root = Path(__file__).resolve().parent
    jobs = [
        "filter",
        "printed",
        "order_checks",
        "cold_checks",
        "profile_check",
        "norm_checks",
        "universal_checks",
        "counts",
        "arithmetic",
        "two_checks",
        "extremal",
        "upper_checks",
        "near_cert",
    ]
    for name in jobs:
        args = [sys.executable, "-BSOu", str(root / (name + ".py"))]
        if name == "near_cert":
            args.append("--check")
        print("Checking", name, flush=True)
        subprocess.run(args, check=True, cwd=root)
    print("All verification programs passed.")


if __name__ == "__main__":
    main()
