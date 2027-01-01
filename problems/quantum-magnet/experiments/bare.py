"""Archive the path-level zero-energy control from the thermal experiment."""
from collections import Counter
from pathlib import Path
import argparse
import hashlib
import json
import math
import os
import shutil
import subprocess
import tempfile

import decoding as lab


def control(exe):
    trials, seed = 20000, 898982722
    device = lab.serialize(1, [set()], [], [{0}], [{0}])
    paths = lab.simulate(exe, device, [(trials, 0, seed)])
    points = []
    for i, t in enumerate(lab.TIMES):
        column = [row[4*i:4*i+4] for row in paths]
        counts = Counter(d for d, _, _, _ in column)
        assert all(d == a and e == 0 for d, a, e, _ in column)
        events = sum(x for _, _, _, x in column)
        assert abs(events-3*t*trials) <= 6*math.sqrt(3*t*trials)+1
        for j in range(4):
            p = (1+(3 if j == 0 else -1)*math.exp(-4*t))/4
            assert abs(counts[j]-trials*p) <= 6*math.sqrt(trials*p*(1-p))+1
        points.append(dict(events=events, cost=0,
                           outcomes="".join(str(d) for d, _, _, _ in column)))
    sources = {p: hashlib.sha256((lab.HERE/p).read_bytes()).hexdigest()
               for p in ("bare.py", "decoding.cpp", "decoding.py", "contacts.py")}
    return dict(sources=sources, trials=trials, seed=seed, times=lab.TIMES,
                legend="0 I, 1 X, 2 Z, 3 Y. Both reads agree. Path order preserved.",
                points=points)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    target = lab.ROOT/"runs"/"bare.json"
    compiler = os.environ.get("CXX", shutil.which("clang++") or "c++")
    work = lab.ROOT/"work"
    work.mkdir(exist_ok=True)
    env = dict(os.environ, CLANG_MODULE_CACHE_PATH=str(work/"clang-cache"))
    with tempfile.TemporaryDirectory(dir=work, prefix="bare-", ignore_cleanup_errors=True) as d:
        exe = Path(d)/"sim"
        subprocess.run([compiler, "-std=c++17", "-O3", "-Wall", "-Wextra", "-pedantic",
                        str(lab.HERE/"decoding.cpp"), "-o", str(exe)], env=env, check=True)
        data = control(exe)
    print("Control event totals", [x["events"] for x in data["points"]])
    if args.record:
        temp = work/"bare.new"
        temp.write_text(json.dumps(data, indent=2, allow_nan=False)+"\n")
        temp.replace(target)
    else:
        assert data == json.loads(target.read_text()), "control replay differs"


if __name__ == "__main__":
    main()
