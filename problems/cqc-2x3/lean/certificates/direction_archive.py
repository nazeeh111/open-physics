"""Reconstruct the ordered disk strings and read them back through Lean.

No digest or external calculation is used in a proof. The two Lean counts
concern the shape of the data. They do not check any disk inequality.
"""
from hashlib import sha256
from pathlib import Path
import argparse
import gzip
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import cap_replay
import direction_table
import disk_archive
import record_replay
from record_replay import require

SOURCE = "4b1cf9260fe7ddf6d7b8d7b5d4145b0027d8189b386d0124db3366e9287c7b21"
OUTPUT = "cfb3ee171ef5ea9ee96a98e5135b2397880d40bd91e23a85524baf575d515688"


def files():
    for kind in "BTU":
        name, digest, *_ = disk_archive.PACKS[kind]
        item = HERE/name
        h = sha256()
        with gzip.open(item, "rb") as f:
            for chunk in iter(lambda: f.read(1 << 20), b""):
                h.update(chunk)
        require(h.hexdigest() == digest, "disk archive "+kind)
        yield item


def prepare(src):
    expected = direction_table.generate(list(files()), src)
    require(cap_replay.hash_source(src/"DirectionTable.lean") == SOURCE, "table source")
    require(sha256(expected.encode()).hexdigest() == OUTPUT, "expected output")
    return expected


def compare(dest, expected):
    env = dict(os.environ)
    env["LEAN_PATH"] = str(dest/"lib")+os.pathsep+env.get("LEAN_PATH", "")
    cmd = ["lean", "-j1", "-s131072", "-DwarningAsError=true", "--run",
           str(HERE/"DirectionReadback.lean")]
    with (dest/"decoded.txt").open("x") as f:
        subprocess.run(cmd, stdout=f, env=env, check=True)
    require((dest/"decoded.txt").read_bytes() == expected.encode(), "Lean readback")
    print("Matched all 3,226 directions and precision flags at the original 1,753 addresses.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new output directory")
    parser.add_argument("--generate-only", action="store_true")
    args = parser.parse_args()
    dest = args.directory.resolve()
    dest.mkdir(parents=True, exist_ok=False)
    record_replay.generate(dest)
    expected = prepare(dest/"CQC")
    if not args.generate_only:
        cap_replay.run(dest, ["DirectionTable"], None)
        require((dest/"reports.txt").read_bytes() == (HERE/"direction-table-axioms.txt").read_bytes(),
                "shape reports")
        compare(dest, expected)


if __name__ == "__main__":
    main()
