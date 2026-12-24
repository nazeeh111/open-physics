#!/usr/bin/env python3
"""Replay the finite part of the cubic example with and without a mutation."""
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
    "check.py": "41348d1cef66a807f7e39a9ce4986f3a4b302e8a01d139d14d3fdfadf2675e9b",
    "objective.md": "eeef812583b9017ff541dd1c75df91b6930cd6c65a63df75e8dd9f6f30946742",
    "amplification.py": "7cfb6b8ef35f798187562563ef5a72aafd97340aee93050783da456cd7c0a489",
    "costs.json": "2d4244b131071af996324d0e4acbe074d61ccb91799dea59ffe68a53b4ff3a66",
    "answer.json": "6fdeac474cbfbb0fb7874a6f31910cce926276e9bae00836efd3ebac13426e2f",
    "project.json": "edf9c6024d9ad6b14a62c5ba78da68fcd1df0daee83a7dc6ae5baf09d763f655",
}


def execute(folder, response):
    request = {"objective": (folder/"objective.md").read_text(), "response": response}
    run = subprocess.run([sys.executable, "-BO", "check.py"], cwd=folder,
                         input=json.dumps(request), text=True, capture_output=True, check=True)
    return json.loads(run.stdout)


def replay(folder):
    paths = {"amplification.py": ROOT/"software/amplification.py",
             "costs.json": ROOT/"results/amplify-6-2-0.lp.json"}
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
    answer["certificate"]["amplitude"] = "11942/8192"
    if execute(folder, answer) != {"status": "unresolved", "detail": "wrong amplitude"}:
        raise ValueError("changed amplitude did not fail as intended")
    print("The changed numerator was rejected.")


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
