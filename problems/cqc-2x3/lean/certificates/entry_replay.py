"""Rebuild individual rectangle applications from the recorded data.

Run in the pinned Lake environment after building CQC.RectangleWitness.
The lookup files and certificates are inputs to proof checking.
"""
from pathlib import Path
import argparse
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import cap_replay
import record_replay
from record_replay import require


EXAMPLES = {
    "U01_0001": ["RecordU01", "DiskURows", "DiskUFront", "DiskUBack", "DiskUProved",
                 "MatrixU01At0001", "VerifiedU01"],
}

# The joint statement on the union also needs the original entry.
EXAMPLES["U01_0011"] = EXAMPLES["U01_0001"] + [
    "DiskPairU01_0011Front", "DiskPairU01_0011Back", "DiskPairU01_0011",
    "MatrixU01At0011", "VerifiedEleven",
]


def generate(dest, example):
    order = EXAMPLES[example]
    records = record_replay.generate(dest)
    require(len(set(order)) == len(order), "duplicate module")
    for name in order:
        file = name+".lean"
        path = dest/"CQC"/file
        if name.startswith("Record"):
            require(name in records and path.is_file(), "missing generated entry")
        else:
            require(not path.exists(), file)
            shutil.copyfile(HERE/"CQC"/file, path)
    print("Ready to check", len(order), "modules for", example, flush=True)
    return order


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="fresh directory")
    parser.add_argument("--entry", choices=sorted(EXAMPLES), default="U01_0001")
    parser.add_argument("--generate-only", action="store_true")
    args = parser.parse_args()
    dest = args.directory.resolve()
    dest.mkdir(exist_ok=False, parents=True)
    modules = generate(dest, args.entry)
    if not args.generate_only:
        cap_replay.run(dest, modules, None)
        report = HERE/("entry-"+args.entry.lower()+"-axioms.txt")
        require((dest/"reports.txt").read_bytes() == report.read_bytes(), "axiom report differs")


if __name__ == "__main__":
    main()
