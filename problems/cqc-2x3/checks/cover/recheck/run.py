"""Replay the independent checks from the research checkout."""

import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main():
    subprocess.run(
        [sys.executable, "-IBu", str(HERE.parent / "verify.py"), "--lean-data"],
        check=True,
    )
    for name in (
        "equality",
        "three",
        "reconstruction",
        "geometry",
        "audit",
        "compare",
        "singular",
        "direct",
        "center",
        "matrices",
    ):
        print("Checking", name, flush=True)
        subprocess.run([sys.executable, "-IBu", str(HERE / (name + ".py"))], check=True)
    print("All ten supplementary checks passed.")


if __name__ == "__main__":
    main()
