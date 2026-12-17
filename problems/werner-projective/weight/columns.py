"""Load the certificate and replay the coefficient tests with signed integers."""

from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import subprocess
import sphere8

HERE = Path(__file__).resolve().parent
HASH = "c490ce7fdb40ce55c301f60c9c6e1a59833ac09df8b63e5d8b431918f0e68c3e"


def read():
    b = (HERE / "squares.json").read_bytes()
    if sha256(b).hexdigest() != HASH:
        raise ValueError("Unexpected squares file")
    d = json.loads(b)
    assert d["scale"] == 10**11 and len(d["tests"]) == 144
    print("Sums of squares", HASH, flush=True)
    return d["tests"]


def send(f, law, proof):
    for orbit, a in law["orbits"]:
        print(len(orbit), *orbit, a, file=f)
    print(*law["response"], file=f)
    for key, terms in proof.items():
        print(key, len(terms), file=f)
        for k, d, rows in terms:
            print(k, d, len(rows), file=f)
            for row in rows:
                print(*row, file=f)


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    law = sphere8.read()
    proof = read()
    with TemporaryDirectory(
        prefix="eight-columns-", ignore_cleanup_errors=True
    ) as folder:
        exe = Path(folder) / "columns"
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++20",
                "-O3",
                str(HERE / "columns.cpp"),
                "-o",
                str(exe),
            ],
            check=True,
        )
        with subprocess.Popen([str(exe)], stdin=subprocess.PIPE, text=True) as job:
            with job.stdin as f:
                send(f, law, proof)
            if job.wait() != 0:
                raise RuntimeError("Polynomial comparison failed")


if __name__ == "__main__":
    main()
