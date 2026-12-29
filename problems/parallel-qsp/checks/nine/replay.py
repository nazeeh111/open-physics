"""Replay at nine roots and test corrupted powers, ranges, roots and signs."""

import json
from copy import deepcopy
from pathlib import Path

from check import A, B, cost, points, verify

HERE = Path(__file__).resolve().parent


def replay():
    answer = json.loads((HERE / "answer.json").read_bytes())
    job = {"objective": (HERE / "objective.md").read_text(), "response": answer}
    report = verify(job)
    if report.get("status") != "verified":
        raise ValueError(report)
    print(report["detail"])
    c, _ = points(answer["certificate"])
    for p in [2983, 2985]:
        for word in [A, B]:
            lo = cost(c, p, word, False)
            hi = cost(c, p, word, True)
            print(
                p,
                "A" if word == A else "B",
                int(10**12 * lo),
                -((-(10**12) * hi) // 1),
                "units of 1e-12",
            )
    for key in ("switch", "cover", "extrema", "root_centers", "first", "second"):
        bad = deepcopy(job)
        z = bad["response"]["certificate"]
        if key == "cover":
            z[key][0][0] += 2
        elif key == "switch":
            z[key] -= 2
        else:
            z[key][0] += 10
        try:
            verify(bad)
        except ValueError:
            continue
        raise ValueError(f"accepted altered {key}")
    print("Six altered responses rejected.")


if __name__ == "__main__":
    replay()
