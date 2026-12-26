"""Rebuild the concrete rectangle records and check their correspondence to the geometric cover."""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
TILES = ROOT.parent / "checks" / "cover" / "tiles"
sys.path.insert(0, str(HERE))
import cap_replay
import read_tiles
import tiles


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def check_hashes(src, case, files):
    manifest = (HERE / (case + "-source.sha256")).read_text().splitlines()
    rows = [line.split() for line in manifest]
    require(sorted(name for _, name in rows) == sorted(files), "manifest file list for " + case)
    for key, name in rows:
        require(cap_replay.hash_source(src / name) == key, "changed file " + name)
    return [name[:-5] for _, name in rows]


def generate(dest, folder=TILES):
    src = dest / "CQC"
    src.mkdir(parents=True, exist_ok=False)
    tiles.labels(src)
    names, modules = tiles.records(folder, src)
    tiles.route(src, folder, names, modules)
    read_tiles.read(folder, src, ROOT / "CQC")
    files = [p.name for p in src.glob("*.lean")]
    require(len(files) == 28, "record source count")
    order = check_hashes(src, "tile", files)
    require(order == modules + ["TileIndex", "TileItinerary"], "record dependency order")
    # TileIndex is part of the ordinary build. The reader above checks it byte for byte.
    return modules + ["TileItinerary"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new output directory")
    parser.add_argument("--generate-only", action="store_true")
    args = parser.parse_args()
    dest = args.directory.resolve()
    dest.mkdir(parents=True, exist_ok=False)
    order = generate(dest)
    if not args.generate_only:
        cap_replay.run(dest, order, "RecordedProved")
        require((dest / "reports.txt").read_bytes() == (HERE / "record-axioms.txt").read_bytes(),
                "record report differs")


if __name__ == "__main__":
    main()
