#!/usr/bin/env python3
"""Run the finite checks in the qubit capacity project. Standard Python only."""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TASKS = (
    "rails", "goel/three", "goel/precision", "parameters", "monogamy",
    "symmetric", "blocks", "cloner", "large_spin", "ranktwo", "orbits",
    "cut_spectra", "predictors", "degree",
    "flagged", "reverse_flags", "mixture", "pauli_flags",
)


def main():
    if sys.version_info < (3, 11) or not __debug__:
        raise RuntimeError("use Python 3.11 or newer with assertions enabled")
    for name in TASKS:
        path = HERE / (name + ".py")
        print(f"\n[{name}]", flush=True)
        subprocess.run([sys.executable, "-I", "-B", str(path)], cwd=HERE, check=True)
    print(f"\nAll {len(TASKS)} finite checks passed.")


if __name__ == "__main__":
    main()
