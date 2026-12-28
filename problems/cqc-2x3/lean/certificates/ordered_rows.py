"""Rebuild the proofs tied to particular positions in the two archived tables.

Unlike evaluation in run_table.py, this command asks the Lean kernel to
certify the indicated Boolean values and checks the dependency reports.
It never fills a missing proof from a numerical transcript.
"""
from pathlib import Path
import argparse
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import cap_replay
import matrix_replay
import run_table
from record_replay import require


MATRICES = {
    1023: "T02_0008",
    1272: "U01_0001",
    1282: "U01_0011",
}

APPLICATIONS = [
    "FirstRow", "DiskPairU01_0011Front", "DiskPairU01_0011Back", "DiskPairU01_0011",
    "NextRow",
]


def generate(dest):
    order = run_table.generate(dest)
    src = dest/"CQC"
    rows = run_table.matrix_table.load(dest/"plans", src)
    extra = []
    for index, record in MATRICES.items():
        name, entry = rows[index]
        require(name == "r"+record, "address mismatch for "+record)
        module = "Matrix"+record.replace("_", "At")
        generated = matrix_replay.render(name, entry, entry["terms"])
        require((HERE/"CQC"/(module+".lean")).read_text() == generated,
                "matrix proof differs from the ordered archive at "+record)
        extra.extend([module, "Address"+record.replace("_", "At")])
    extra.extend(APPLICATIONS)
    for module in extra:
        file = module+".lean"
        require(not (src/file).exists() and module not in order, "duplicate "+module)
        shutil.copyfile(HERE/"CQC"/file, src/file)
        order.append(module)
    return order


def expected():
    return ((HERE/"rectangle-frame-axioms.txt").read_bytes() +
            (HERE/"matrix-index-axioms.txt").read_bytes() + run_table.reports() +
            (HERE/"ordered-rows-axioms.txt").read_bytes())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path, help="fresh working directory")
    p.add_argument("--generate-only", action="store_true")
    args = p.parse_args()
    dest = args.directory.resolve()
    dest.mkdir(parents=True, exist_ok=False)
    order = generate(dest)
    print("Prepared", len(order), "modules, ending at", order[-1], flush=True)
    if not args.generate_only:
        cap_replay.run(dest, order, None)
        require((dest/"reports.txt").read_bytes() == expected(), "theorem reports differ")
        print("All individual proofs in this run passed.", flush=True)


if __name__ == "__main__":
    main()
