"""Independently check the switch and rejection of three false answers."""

import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def execute(answer):
    data = {"objective": (HERE / "objective.md").read_text(), "response": answer}
    return json.loads(
        subprocess.run(
            [sys.executable, "-BO", "check.py"],
            cwd=HERE,
            input=json.dumps(data),
            text=True,
            capture_output=True,
            check=True,
        ).stdout
    )


def replay():
    data = (HERE / "answer.json").read_bytes()
    answer = json.loads(data)
    report = execute(answer)
    if (
        report.get("status") != "verified"
        or report.get("verified_claim") != answer["claim"]
    ):
        raise ValueError(report)
    print(report["detail"])
    for key in ("at_15", "at_17", "split"):
        altered = json.loads(data)
        altered["certificate"][key][0] += 2
        if execute(altered) != {"status": "unresolved", "detail": "certificate"}:
            raise ValueError("altered certificate accepted")
    print("Rejected changes to each endpoint comparison and to the assignment.")


if __name__ == "__main__":
    replay()
