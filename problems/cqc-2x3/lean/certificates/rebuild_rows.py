"""Prepare a clean Lake project and check the proof archive against the actual rows.

Run from lean/. The destination is created once. No compiled objects,
compiler caches, or numerical answers are required to prepare this tree.
"""
from hashlib import sha256
from pathlib import Path
import argparse
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from record_replay import require
import interval_build
import kernel_batch as batch
import row_snapshot as ledger


def choices(t, i):
    # The first runs checked direct terms or kept the parts together.
    name = t[0]
    for side in ("Matrix", "Disk"):
        n = batch.iv.named(i, side)
        yield n, batch.iv.decision(i, name, side)
        if side == "Disk":
            for count in (2, 6, 8, 12, 16, 26, 46, 80):
                yield n, batch.parts(i,t,side,count)
        elif i >= 992:
            yield n, batch.parts(i,t,side,1)
    yield from batch.unsplit(i,t)
    # Stream exactly the stages of batch.modules. A row with a matrix
    # receipt alone never needs a proposed disk proof to match that receipt.
    yield from ((n,s) for _,n,s in batch.stages(i,t,single_step=True))
    yield from ((n,s) for j,n,s in batch.stages(i,t) if j == 1)
    yield from ((n,s) for j,n,s in batch.stages(i,t,previous_plan=True) if j == 1)


def check(dest, data):
    rows = batch.archive(dest)
    need = set(data["pairs"]) | set(data["single"]["M"]) | set(data["single"]["D"])
    for name in data["proofs"]:
        need.add(int(ledger.MODULE.fullmatch(name)[2]))
    require(sorted(batch.remaining_rows.DONE) == data["earlier"], "earlier rows")
    require(need.isdisjoint(batch.remaining_rows.DONE), "overlap")
    for i in need & batch.PARTNER:
        require(i in data["pairs"] and all(
            data["proofs"][f"Proof{s}{i:04d}"]["job"] == "bridge"
            for s in ("Disk","Matrix")), "bridge credit")
    # Cross-check the physical rectangle boundaries in the paper.
    edges = [2500,2625,2750,2875,3000,3125,3250,3500,3750,4000]
    for i,(a,b) in enumerate(zip(edges,edges[1:]),1306):
        require(rows[i][1]["box"] == [8000000,12000000,10000*a,10000*b], i)
        require(i in data["earlier"]+data["pairs"], i)
    require(rows[1299][1]["box"] == [4000000,8000000,40000000,42500000], "1299")
    require(1299 in data["pairs"], "row 1299")
    require(sum(t[1]["leaves"] for t in rows)==5608, "leaf count")
    require(sum(1+(t[3] is not None) for t in rows)==3226, "direction count")
    by_row = {i:{} for i in need}
    for name, rec in data["proofs"].items():
        by_row[int(ledger.MODULE.fullmatch(name)[2])][name]=rec["sha256"]
    for i, wanted in by_row.items():
        for name, text in choices(rows[i],i):
            if wanted.get(name) == sha256(text.encode()).hexdigest():
                del wanted[name]
                if not wanted:
                    break
        require(not wanted, ("unmatched source",i,list(wanted)))
    print("Matched every archived Lean source against regenerated inputs.")
    print("All ten physical rectangles have the published boundaries.")


def build(dest):
    data, saved = ledger.inspect()
    interval_build.prepare(dest,1307,1315)
    check(dest,data)
    out = dest/"CQC"
    staging = dest/"sources"
    ledger.render(data,saved,staging)
    for f in staging.glob("*.lean"):
        g = out/f.name
        if g.exists():
            require(g.read_bytes()==f.read_bytes(),f.name)
        else:
            f.rename(g)
    print("Use Lake in",dest,"to check the chosen proofs.")
    print("The preparation step alone checks no numerical theorem.")


if __name__ == "__main__":
    arg=argparse.ArgumentParser(description=__doc__)
    group=arg.add_mutually_exclusive_group(required=True)
    group.add_argument("--prepare",type=Path)
    group.add_argument("--check",type=Path)
    args=arg.parse_args()
    if args.prepare:
        build(args.prepare.resolve())
    else:
        check(args.check.resolve(),ledger.inspect()[0])
