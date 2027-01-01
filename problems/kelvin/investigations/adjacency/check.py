"""Run all six checks in fresh standard-library Python processes."""
from pathlib import Path
import subprocess
import sys

if __name__ == "__main__":
    if len(sys.argv) not in (1, 3):
        raise SystemExit("python3 -B check.py [Challenge.lean A15Bridge.lean]")
    folder = Path(__file__).resolve().parent
    for name in ("barrels", "model", "jeong", "standard", "contacts", "patch"):
        print(f"\n{name}.py", flush=True)
        args = sys.argv[1:] if name == "jeong" else []
        subprocess.run([sys.executable, "-B", str(folder / (name + ".py")), *args], check=True)
