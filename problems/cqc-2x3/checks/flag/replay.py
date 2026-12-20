"""Replay the exact checks after confirming the ancillary inputs."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

base = Path(__file__).resolve().parent
proof = ["weights.py", "endpoint.py", "angle.py", "examples.py"]
expected = set(proof + ["physical.py", "replay.py"])
seen = set()
for line in (base/"inputs.sha256").read_text(encoding="ascii").splitlines():
    digest, name = line.split()
    if name in seen or name not in expected:
        raise ValueError("unexpected or duplicate input")
    seen.add(name)
    if digest != sha256((base/name).read_bytes()).hexdigest():
        raise ValueError("checksum mismatch on "+name)
if seen != expected:
    raise ValueError("incomplete manifest")
for script in proof:
    subprocess.run([sys.executable, "-IB", script], cwd=base, check=True)
print("All four exact checks passed.")
