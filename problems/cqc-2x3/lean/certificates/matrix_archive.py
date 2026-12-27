"""Reconstruct the proposed matrix tests and check the Lean decoder.

The archived digest covers the uncompressed data. No trust in this digest,
the schedule generator or this readback is required by the soundness theorem.
For numerical checks use matrix_plans.py. For an individual reduction use
matrix_replay.py with the lengths stored in the record.
"""
from hashlib import sha256
from pathlib import Path
import argparse
import gzip
import json
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import cap_replay
import matrix_plans
import matrix_table
import record_replay
from record_replay import require

PAYLOAD = "9d89356ef9d5e4205d0077b201fad5fc4484f91e872bbe13c54362fd0140e243"
SOURCE = "9e39ec08671ec63627cc0883b4e9630e618e8c299208d4e2acb1c882f7d44f5d"
OUTPUT = "6d6c9faecfb65a14bfc928ab88492b4dc4273bd0e2a81cbee13f24d1371d3db0"


def load():
    raw = gzip.decompress((HERE/"matrix-plans.json.gz").read_bytes())
    require(sha256(raw).hexdigest() == PAYLOAD, "archived matrix data")
    return json.loads(raw, object_pairs_hook=matrix_plans.unique)


def prepare(folder, plans, files):
    matrix_plans.unpack(files, plans)
    expected = matrix_table.generate(plans, folder)
    require(cap_replay.hash_source(folder/"MatrixTable.lean") == SOURCE, "table source")
    require(sha256(expected.encode()).hexdigest() == OUTPUT, "table readback")
    return expected


def compare(directory, expected):
    names, _ = matrix_table.identifiers(directory/"CQC")
    env = dict(os.environ)
    env["LEAN_PATH"] = str(directory/"lib")+os.pathsep+env.get("LEAN_PATH", "")
    cmd = ["lean", "-s131072", "-DwarningAsError=true", "--run",
           str(HERE/"WordReadback.lean"), *(n[1] for n in names)]
    with (directory/"decoded.txt").open("x") as f:
        subprocess.run(cmd, env=env, stdout=f, check=True)
    require((directory/"decoded.txt").read_text() == expected, "Lean readback")
    print("Matched every series length, split and pivot in all 1,753 records.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new directory")
    parser.add_argument("--generate-only", action="store_true")
    args = parser.parse_args()
    dest = args.directory.resolve()
    dest.mkdir(parents=True, exist_ok=False)
    record_replay.generate(dest)
    expected = prepare(dest/"CQC", dest/"plans", load())
    print("Generated the full proposed Lean table.", flush=True)
    if not args.generate_only:
        cap_replay.run(dest, ["MatrixTable"], None)
        require((dest/"reports.txt").read_bytes() == (HERE/"matrix-table-axioms.txt").read_bytes(),
                "shape reports")
        compare(dest, expected)


if __name__ == "__main__":
    main()
