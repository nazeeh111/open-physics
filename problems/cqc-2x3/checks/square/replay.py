"""Run all checks from an unpacked source archive or a working tree."""
import hashlib
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
names = ["verify", "independent", "examples", "states", "control", "obstruction", "limits"]
expected = {key+".py" for key in names} | {"replay.py", "gram_1_1.json", "gram_5_2.json", "examples.txt"}
seen = set()
for line in (here/"inputs.sha256").read_text().splitlines():
    digest, file = line.split()
    if file not in expected or file in seen:
        raise ValueError(file)
    seen.add(file)
    if hashlib.sha256((here/file).read_bytes()).hexdigest() != digest:
        raise ValueError("input changed: "+file)
if expected != seen:
    raise ValueError("incomplete input list")
for name in names:
    print(name+".py", flush=True)
    # -I prevents settings such as PYTHONOPTIMIZE from disabling assert.
    cmd = [sys.executable, "-I", "-B", "-u", str(here/(name+".py"))]
    if name == "examples":
        data = subprocess.check_output(cmd, cwd=here)
        if data != (here/"examples.txt").read_bytes():
            raise ValueError("example transcript changed")
        print(data.decode("ascii"), end="", flush=True)
    else:
        subprocess.run(cmd, cwd=here, check=True)
print("All checks passed.")
