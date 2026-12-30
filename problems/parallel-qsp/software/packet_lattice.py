"""Verify matched four-probe and general integer-programming certificates."""

from argparse import ArgumentParser
from csv import DictWriter
from io import StringIO
from pathlib import Path

from packet_examples import MIXED, distinct
from packet_plane_batch import overlap
from packet_planes_check import verify
from solve import save
from verify import integer, read, require


def compare(root, build=False, steps=100):
    from price_check import verify as general

    folder = root / "lattice"
    if build:
        folder.mkdir(exist_ok=True, parents=True)
    out = StringIO()
    writer = None
    for i in range(4):
        name = f"cloud-{i + 1}"
        spec = distinct(*MIXED[i])
        item = {"k": 2, "q": MIXED[i][0] // 2, "quadratics": spec["types"]}
        file = folder / (name + ".json")
        line = root / "lines" / file.name
        ans = verify(spec, read(line), True)
        previous = read(file) if file.exists() else None
        if previous is not None:
            checked = general(item, previous, bits=48)
        if build and (previous is None or not checked["complete"]):
            from price_solve import Search

            search = Search(item, 48, previous)
            doc = search.run(integer(steps, 1))
            general(item, doc, bits=48)
            save(doc, file)
        report = general(item, read(file), bits=48)
        if not report["complete"]:
            print(
                name,
                report["nodes"]["pending"],
                "pending. Run --build again.",
                flush=True,
            )
            continue
        require(report["exact_choice"], "unresolved")
        overlap(ans, report)
        row = {
            "case": name,
            "n": MIXED[i][0],
            "types": len(spec["types"]),
            "line_pairs": ans["probes"],
            "general_pairs": report["probe_tuples"],
            "line_bytes": line.stat().st_size,
            "general_bytes": file.stat().st_size,
            "K_lo": ans["K"][0],
            "K_hi": ans["K"][1],
        }
        print(row, flush=True)
        if not writer:
            writer = DictWriter(out, list(row), lineterminator="\n")
            writer.writeheader()
        writer.writerow(row)
    require(out.getvalue().count("\n") == 5, "unfinished comparison")
    tab = folder / "certified.csv"
    if build and not tab.exists():
        tab.write_bytes(out.getvalue().encode())
    require(tab.read_bytes() == out.getvalue().encode(), "changed comparison")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("root", type=Path)
    p.add_argument("--build", action="store_true")
    p.add_argument("--steps", type=int, default=100)
    args = p.parse_args()
    compare(args.root, args.build, args.steps)
