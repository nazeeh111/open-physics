#!/usr/bin/env python3
"""Perturb the three-row certificate. No data are written."""
from copy import deepcopy
from gzip import decompress
import json
from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO

HERE = Path(__file__).resolve().parent


def reject(msg, fn, *args):
    try:
        with redirect_stdout(StringIO()):
            fn(*args)
    except ValueError as exc:
        if str(exc) == msg:
            print("Rejected", msg)
            return
        raise
    raise RuntimeError("unexpected acceptance for "+msg)


def main():
    a = run_path(str(HERE / "cyclic.py"))
    b = run_path(str(HERE / "cyclic_cross.py"))
    data = json.loads(decompress((HERE / "cyclic.json.gz").read_bytes()))
    test = a["verify"]
    reject("parameter range", test, dict(data, domain=[20, 40, 100]))
    reject("scale", test, dict(data, scale=-data["scale"]))
    reject("unknown relation", list, a["relation"](["K", 2, 0, 3]))
    # A checked linear identity can fail without changing positivity.
    broken = deepcopy(data)
    broken["relations"][0][1][1] += 1
    reject("coefficient mismatch", test, broken)
    blocks = []
    for entries in data["lower"]:
        M = [[(0, 0, 0) for _ in range(72)] for _ in range(72)]
        for i, j, c in entries:
            M[i][j] = M[j][i] = tuple(c)
        blocks.append(M)
    reject("raw trace difference", b["trace_check"], broken, blocks)
    # Force a nonzero entry in D times a null column.
    M = deepcopy(blocks[0])
    M[0][0] = tuple(z+1 for z in M[0][0])
    reject("cubic null relation", a["positive"], 0, M, data["scale"])
    reject("kernel", b["check_matrix"], M, 0, data["scale"])
    # A coordinate outside all these columns permits a negative diagonal
    # with all prescribed kernel identities still satisfied.
    j = next(i for i, (_, _, u) in enumerate(a["indices"](0)) if a["deg"](u))
    M = deepcopy(blocks[0])
    M[j][j] = (-data["scale"],)*3
    reject("nonpositive leading principal minor", a["positive"], 0, M, data["scale"])
    reject("nonpositive pivot", b["check_matrix"], M, 0, data["scale"])


if __name__ == "__main__":
    main()
