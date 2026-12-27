"""Reconstruct and check the compressed example, with two negative controls."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
DIGESTS = {
    "objective.md": "a7c94a3f5c087a2d5db6ac6931c9244458d04085f9846e9a3822608ea11173a8",
    "answer.json": "bd7f7d172e279ae99fdaee613bd4ec151adb97f7e38a3555839db03111e884a6",
    "project.json": "009f4ce418175517c7ad64868773d4a4069603299d9cb880dbf5473787534ec8",
    "evaluate.py": "96b6cdd8e42f3f94c4fa9db0071c37b08de8eb3c2996817e240f9ed00402faf5",
    "large_relative.py": "0b0e3bd91c04ef0cd25dd8efa99076d23ee28b8a9ebefa24d29ae4c3a087e400",
    "check.py": "c8b1454542652918e509f38646cc15139602d3aa74db61679a454022148beca0",
    "large.json": "fb41391bddd07fc18d261805b92436f1912193547445aad7c09b88dd675cf4ce"
}


def replay(out):
    for name, expected in DIGESTS.items():
        src = HERE.parent/"software" if name in ("check.py", "large_relative.py") else HERE
        content = (src/name).read_bytes()
        if sha256(content).hexdigest() != expected:
            raise ValueError("changed evidence "+name)
        with (out/name).open("xb") as f:
            f.write(content)
    raw = (out/"answer.json").read_text()
    for control in ("valid", "coverage", "left peak"):
        answer = json.loads(raw)
        rows = answer["certificate"]["rows"]
        if control == "coverage":
            rows[0][1] = 1
        elif control == "left peak":
            rows[1][0], rows[2][3] = rows[2][3], rows[1][0]
        claim = dict(objective=(out/"objective.md").read_text(), response=answer)
        p = subprocess.run([sys.executable, "-BSO", "evaluate.py"], cwd=out, check=True,
                           input=json.dumps(claim), text=True, capture_output=True)
        result = json.loads(p.stdout)
        if control == "valid":
            if result["status"] != "verified" or result["verified_claim"] != answer["claim"]:
                raise ValueError(result)
        elif result != dict(status="unresolved", detail=control):
            raise ValueError(result)
        print(control, result["status"], result["detail"])


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--stage", type=Path, help="keep a copy in this new directory")
    args = ap.parse_args()
    if args.stage:
        args.stage.mkdir()
        replay(args.stage)
    else:
        with TemporaryDirectory() as tmp:
            replay(Path(tmp))
