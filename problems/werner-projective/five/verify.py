"""Audit the data and run both exact five-column verifiers."""

import subprocess
import sys
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def main():
    digest, name = (ROOT / "SHA256SUMS").read_text().split()
    if (
        name != "pentagon.json"
        or sha256((ROOT / name).read_bytes()).hexdigest() != digest
    ):
        raise ValueError("Check pentagon.json against the supplied SHA256SUMS.")
    for verifier in ("pentagon.py", "polar.py"):
        print("Running", verifier, flush=True)
        subprocess.run([sys.executable, "-EBu", str(ROOT / verifier)], check=True)
    print("Both computations passed for five columns.")


if __name__ == "__main__":
    main()
