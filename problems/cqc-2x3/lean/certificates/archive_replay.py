"""Regenerate the cap, square and recorded rectangles in a single Lean search path.

The final module gives an equivalent set of tests on the 1,753 indices.
Successful compilation does not discharge the numerical hypotheses.
"""
from pathlib import Path
import argparse
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import cap_replay
import rectangle_replay
import regional_replay
import visit_index
from record_replay import check_hashes, require


def generate(dest):
    modules = regional_replay.specials(dest)
    src = dest / "CQC"

    def add(name, source=HERE):
        file = name+".lean"
        require(not (src/file).exists(), "duplicate source "+name)
        shutil.copyfile(source/"CQC"/file, src/file)
        modules.append(name)

    add("SpecialRegions")
    add("SupportRegions")
    require(len(modules) == 261, "regional module count")
    folder = dest / "rectangles"
    order = rectangle_replay.generate(folder, "frame")
    require(len(order) == 103, "rectangle module count")
    for name in order:
        add(name, folder)
    add("ArchiveConclusion")
    add("ArchiveWitness")
    generated = visit_index.generate(src, src)
    require(check_hashes(src, "visits", [n+".lean" for n in generated]) == generated,
            "index module order")
    modules.extend(generated)
    add("IndexedCheck")
    require(len(modules) == len(set(modules)) == 369, "joint module count")
    require({p.stem for p in src.glob("*.lean")} == set(modules), "unexpected source")
    print("Prepared", len(modules), "modules through", modules[-1]+".", flush=True)
    return modules


def expected():
    names = ["cap", "square", "cap-rank", "square-rank", "regional",
             "support-region", "rectangle-frame", "archive"]
    return b"".join((HERE/(name+"-axioms.txt")).read_bytes() for name in names)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="fresh output directory")
    parser.add_argument("--generate-only", action="store_true")
    args = parser.parse_args()
    dest = args.destination.resolve()
    dest.mkdir(parents=True, exist_ok=False)
    modules = generate(dest)
    if not args.generate_only:
        cap_replay.run(dest, modules, None)
        require((dest/"reports.txt").read_bytes() == expected(), "joint axiom report mismatch")


if __name__ == "__main__":
    main()
