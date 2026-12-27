"""Recheck the published assignments and reject a changed claim and split."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PIN = {
    "answer.json": "4e45549886451bd158e7f40068a4ebd19cb01a6beb24728dff6d88ddfc96e5c9",
    "check.py": "7734b1adf8b62c710d3fedcc8e368557cf44df5cc755a028dbb4a298c8906b98",
    "objective.md": "1b19e53f33489e105da6446e473d8293ad0c81b28ed65f2cd9feca34308729dd",
    "project.json": "4a3642bccdb7c1fa693a2e163691616b6b8983fdc31b6a8fa2ed58d3fea0e96c",
    "proof0.json": "91acbdeb81a2add25729469e6ba17861b8c71ffde929825fb67f0653299f490d",
    "proof1.json": "e8da45238397f61a41a15d0960735206e36fda7247dff1784952202ac75a3312",
    "proof2.json": "6519637bc4f3c395223ebf0f1cd6880abd7d6ea7746eb276b0ba253489e3ff65"
}


def execute(folder, answer):
    data = {"objective": (folder/"objective.md").read_text(), "response": answer}
    return json.loads(subprocess.run([sys.executable, "-BO", "check.py"], cwd=folder,
                      input=json.dumps(data), text=True, capture_output=True, check=True).stdout)


def replay(folder):
    proof = {f"proof{j}.json": HERE.parents[1]/"rings"/f"u2-k2-m4096-r{j}.proof.json"
             for j in range(3)}
    for key,digest in PIN.items():
        data = proof.get(key, HERE/key).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError("evidence changed for "+key)
        with (folder/key).open("xb") as f:
            f.write(data)
    answer = json.loads((folder/"answer.json").read_bytes())
    report = execute(folder, answer)
    if report.get("status") != "verified" or report["verified_claim"] != answer["claim"]:
        raise ValueError(report)
    print(report["detail"])
    answer["certificate"]["trials"][0] -= 1
    if execute(folder, answer) != {"status":"unresolved", "detail":"certificate"}:
        raise ValueError("false trial count was accepted")
    answer["certificate"]["trials"][0] += 1
    path = folder/"proof1.json"
    prev = path.read_bytes()
    wrong = json.loads(prev)
    f, g = wrong["bins"]
    f[0],g[0] = g[0],f[0]
    try:
        path.write_text(json.dumps(wrong))
        if execute(folder, answer) != {"status":"unresolved", "detail":"sorted half"}:
            raise ValueError("false assignment was accepted")
    finally:
        path.write_bytes(prev)
    print("Rejected the changed trial count and changed assignment.")


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--stage", type=Path, help="also stage Z-Factor inputs in a new folder")
    args = ap.parse_args()
    if args.stage:
        args.stage.mkdir()
        replay(args.stage)
    else:
        with TemporaryDirectory() as temp:
            replay(Path(temp))
