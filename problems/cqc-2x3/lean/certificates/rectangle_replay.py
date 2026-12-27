"""Regenerate and check the discrete proofs for the rectangular cover.

Run from the Lean project, in the pinned Lake environment. See
RectangleChecks.md for the prerequisites and precise scope.
"""
import argparse
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import affine_tiles
import cap_replay
import fifth_tiles
import record_replay
from record_replay import require


STAGES = (
    ("affine", 27, "AffineProved"),
    ("fifth", 12, "MomentsProved"),
    ("cost", 16, "CostsProved"),
    ("frame", 16, "FrameProved"),
)


def generate(dest, through, folder=record_replay.TILES):
    src = dest / "CQC"
    order = record_replay.generate(dest, folder)
    require(len(order) == 27, "record and itinerary count")

    def append(name):
        target = src / (name + ".lean")
        require(not target.exists(), "duplicated module " + name)
        shutil.copyfile(HERE / "CQC" / target.name, target)
        order.append(name)

    append("RecordedProved")
    for stage, size, conclusion in STAGES:
        if stage == "fifth":
            names = fifth_tiles.generate(src, src)
        else:
            names = affine_tiles.generate(src, src, costs=stage == "cost", frame=stage == "frame")
        require(len(names) == size, "generated module count for " + stage)
        manifest = record_replay.check_hashes(src, stage, [name + ".lean" for name in names])
        require(manifest == names, "dependency order for " + stage)
        order.extend(names)
        append(conclusion)
        print(f"Matched all {size} generated {stage} modules.", flush=True)
        if stage == through:
            break
    require(order[-1] == dict((k, n) for k, _, n in STAGES)[through], "last module")
    require(len(set(order)) == len(order), "duplicate module")
    require(set(order) | {"TileIndex"} == {p.stem for p in src.glob("*.lean")}, "source list")
    print(f"Prepared {len(order)} Lean modules through {order[-1]}.", flush=True)
    return order


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new output directory")
    parser.add_argument("--through", choices=[s[0] for s in STAGES], default=STAGES[-1][0])
    parser.add_argument("--generate-only", action="store_true")
    args = parser.parse_args()
    dest = args.directory.resolve()
    dest.mkdir(parents=True, exist_ok=False)
    order = generate(dest, args.through)
    if not args.generate_only:
        cap_replay.run(dest, order, None)
        expected = (HERE / f"rectangle-{args.through}-axioms.txt").read_bytes()
        require((dest / "reports.txt").read_bytes() == expected, "axiom reports differ")


if __name__ == "__main__":
    main()
