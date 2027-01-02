"""Run assertions in the finite proof checks and optionally refresh their transcripts."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
CHECKS = {
    "packets": [], "annulus": [], "dichotomy": [], "mixing": [],
    "gauge": [], "cavities": [], "pressure": ["src/tapes.py"],
    "grid": [], "overlap": ["experiments/compass.py"],
    "twist": [], "pinning": [], "graphs": [], "matrices": [], "program": []
}


def digests():
    names = {f"experiments/{k}.py" for k in CHECKS}
    names.update(p for group in CHECKS.values() for p in group)
    names.update({"tests/supplement.py", "run"})
    return {p: hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in sorted(names)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true',
                        help='Replace the transcript after all checks pass.')
    parser.add_argument('--exact', action='store_true',
                        help='Require byte-identical printed results on this toolchain.')
    args = parser.parse_args()
    if args.record and args.exact:
        parser.error("choose --record or --exact")
    report = ROOT/'runs'/'supplement.json'
    initial = digests()
    saved = None if args.record else json.loads(report.read_text())
    if saved and saved["sources"] != initial:
        raise ValueError("The recorded script versions differ")
    env = dict(os.environ, PYTHONOPTIMIZE="0", PYTHONDONTWRITEBYTECODE="1")
    outputs = {}
    for name in CHECKS:
        extra = ["--matrix"] if name=="overlap" else []
        command = [str(ROOT/"run"), "-W", "error", "experiments/"+name+".py", *extra]
        print("Checking", name, flush=True)
        proc = subprocess.run(command, cwd=ROOT, env=env, text=True,
                              stdout=subprocess.PIPE, check=True)
        if not proc.stdout or not proc.stdout.strip():
            raise RuntimeError("No result from "+name)
        outputs[name] = proc.stdout.strip().splitlines()
        print(outputs[name][-1], flush=True)
    if digests() != initial:
        raise RuntimeError("Inputs changed while running")
    data = {"sources": initial, "outputs": outputs}
    if args.record:
        p = ROOT/"work"/"supplement.new"
        p.parent.mkdir(exist_ok=True,parents=True)
        p.write_text(json.dumps(data,indent=2,allow_nan=False)+"\n",encoding="utf8")
        p.replace(report)
    else:
        if saved["outputs"].keys()!=outputs.keys():
            raise RuntimeError("Check inventory mismatch")
        differences=[k for k in CHECKS if saved["outputs"][k]!=outputs[k]]
        if args.exact and differences:
            raise ValueError("Transcripts differ in "+", ".join(differences))
        print("Transcript differences",differences)
    print(len(CHECKS),"sets of finite assertions passed")


if __name__ == "__main__":
    main()
