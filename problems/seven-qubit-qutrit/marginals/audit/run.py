"""Build the direct-vector checker in a temporary directory and run it."""
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import independent


def main():
    with tempfile.TemporaryDirectory(prefix="marginal-verification-") as folder:
        exe = Path(folder) / "cells"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O2", "-Wall",
                        "-Wextra", str(HERE / "cells.cpp"), "-o", str(exe)], check=True)
        independent.compare(HERE.parent / "data", exe)


if __name__ == "__main__":
    main()
