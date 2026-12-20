"""Verify the polynomial signs, constants, algebra and all nine closed covers."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

base = Path(__file__).resolve().parent
inputs = {"main.cpp", "fixed.hpp", "oracle.hpp", "scalar.py", "hessian.py",
          "algebra.py", "examples.py", "physical.py", "replay.py"}
seen = set()
for line in (base/"inputs.sha256").read_text(encoding="ascii").splitlines():
    digest, name = line.split()
    if name not in inputs or name in seen:
        raise ValueError("unexpected or duplicate input "+name)
    if hashlib.sha256((base/name).read_bytes()).hexdigest() != digest:
        raise ValueError("changed input "+name)
    seen.add(name)
if seen != inputs:
    raise ValueError("incomplete input list")
for tool in ["scalar", "hessian", "algebra", "examples"]:
    subprocess.run([sys.executable, "-IBu", tool+".py"], check=True, cwd=base)
with tempfile.TemporaryDirectory(prefix="plane-") as d:
    exe = Path(d).resolve()/"test-plane"
    cmd = [os.environ.get("CXX", "c++"), "-std=c++17", "-O3", "-ffp-contract=off",
           "-ftrapv", "main.cpp", "-o", str(exe)]
    subprocess.run(cmd, cwd=base, check=True)
    for i in range(9):
        print("Starting test", i, flush=True)
        out = subprocess.check_output([str(exe), str(i)], cwd=base, text=True)
        print(out, end="", flush=True)
        if "INCOMPLETE" in out or out.splitlines()[-1] != f"verified mode {i} pieces [0,64] of 64":
            raise ValueError("incomplete cover")
print("All nine interval covers passed.")
