#!/usr/bin/env python3
"""Replay the Lorentzian enumeration with and without a mutation."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PIN = {
    "answer.json": "f7dd11ec8a864811f501611300518f78cddc8dcd4464b06bab3875c55318a68f",
    "check.py": "c3f1e8a952b373de68d5e1374e25bb5416b8c5ec99c24e4cd91994400e9beb86",
    "project.json": "93915f470f41b14cb9f8ce125bdad0c16a61972af77e21ddcbfa4979a43d48fe",
    "objective.md": "88d3f17c8d96582e62a7b0e1106a81c5e992716f9ac660bc394b29c7f7ff8979",
    "proof.json": "fc2a6d6e9fb1e11a68e401f4cdaf24725f743962db71b1ed4b1e7defe2cd37ac",
}


def execute(folder, response):
    request = {"objective": (folder/"objective.md").read_text(), "response": response}
    run = subprocess.run([sys.executable, "-BO", "check.py"], cwd=folder,
                         input=json.dumps(request), text=True, capture_output=True, check=True)
    return json.loads(run.stdout)


def replay(folder):
    paths = {"proof.json": ROOT/"joins/lorentz-22-2-3.json"}
    for key, digest in PIN.items():
        data = paths.get(key, HERE/key).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError("evidence changed for "+key)
        with (folder/key).open("xb") as f:
            f.write(data)
    answer = json.loads((folder/"answer.json").read_text())
    valid = execute(folder, answer)
    if valid["status"] != "verified" or valid["verified_claim"] != answer["claim"]:
        raise ValueError(valid)
    print(valid["detail"])
    answer["certificate"]["partitions"] += 1
    if execute(folder, answer) != {"status":"unresolved","detail":"partition count changed"}:
        raise ValueError("changed count did not fail")
    print("The altered assignment count was rejected.")
    answer["certificate"]["partitions"] -= 1
    bad = json.loads((folder/"proof.json").read_bytes())
    bad["core"]["job"]["best"]["norms"][0][1] //= 2
    (folder/"proof.json").write_text(json.dumps(bad))
    try:
        if execute(folder, answer)["status"] != "unresolved":
            raise ValueError("false factor bound was accepted")
    finally:
        (folder/"proof.json").write_bytes(paths["proof.json"].read_bytes())
    print("A false factor upper bound was rejected.")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--stage", type=Path, help="also leave the Z-Factor inputs in a new directory")
    args = p.parse_args()
    if args.stage:
        args.stage.mkdir()
        replay(args.stage)
    else:
        with TemporaryDirectory() as directory:
            replay(Path(directory))
