"""Run all proof-critical finite checks from the source archive or full kit.

Use Python 3.11+ with NumPy 2+. No downloads or solver are required.
"""

import os
import subprocess
import sys
from pathlib import Path

SUITES = ("eighth", "proof14", "odd_benchmark")


def main():
    here = Path(__file__).resolve().parent
    env = os.environ.copy()
    for name in (
        "OPENBLAS_NUM_THREADS",
        "MKL_NUM_THREADS",
        "OMP_NUM_THREADS",
        "VECLIB_MAXIMUM_THREADS",
    ):
        env[name] = "1"
    for name in SUITES:
        print(f"Checking {name}", flush=True)
        subprocess.run(
            [sys.executable, "-OB", "-Werror", here / f"{name}.py"],
            cwd=here,
            env=env,
            check=True,
        )
    print("All three finite certificates passed.")


if __name__ == "__main__":
    main()
