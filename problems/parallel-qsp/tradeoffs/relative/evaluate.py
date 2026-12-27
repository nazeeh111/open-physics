"""Closed finite check in a staged folder. See replay.py."""
import json
from pathlib import Path
import sys
from check import insist, load, rational
from large_relative import verify

CLAIM = "The finite lower test exceeds one and the three left peak upper tests are below 0.82, 0.86 and 0.80, respectively, with the prescribed counts."


def check(data):
    insist(data["objective"] == Path("objective.md").read_text(), "objective")
    answer = data["response"]
    item = answer["certificate"]
    insist(answer["claim"] == CLAIM, "claim")
    proposed = load("large.json")
    insist(proposed["n"] == item["n"] and item["lower"] == "1"
           and item["upper"] == ["82/100", "86/100", "80/100"], "parameters")
    proposed["rows"] = item["rows"]
    gap, upper = verify(proposed)
    insist(gap > rational(item["lower"]) and
           all(x < rational(y) for x, y in zip(upper, item["upper"], strict=True)), "comparison")
    return dict(status="verified", verified_claim=CLAIM, detail="Verified the four finite tests.")


if __name__ == "__main__":
    try:
        out = check(json.load(sys.stdin))
    except (ValueError, IndexError, KeyError, TypeError, ArithmeticError) as error:
        out = dict(status="unresolved", detail=str(error))
    print(json.dumps(out))
