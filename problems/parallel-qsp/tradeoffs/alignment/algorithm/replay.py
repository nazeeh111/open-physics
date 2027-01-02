"""Regenerate and check every assignment, certificate, comparison and control."""
from pathlib import Path
import subprocess
import sys


def run():
    root = Path(__file__).resolve().parent
    for args, output in [(["tests.py"], "controls.txt"),
                         (["study.py", "--match"], "benchmark.txt")]:
        result = subprocess.run([sys.executable, "-BSOu", *args],
                                cwd=root, check=True, text=True, stdout=subprocess.PIPE)
        if result.stdout != (root/output).read_text(encoding="utf-8"):
            raise ValueError("output changed in "+args[0])
        print(result.stdout, end="", flush=True)


if __name__ == "__main__":
    run()
