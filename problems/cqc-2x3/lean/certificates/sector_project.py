"""Prepare the complete 327-row implication from source or verify a same-platform join.

The conclusion needs the 77 comparison proofs, the concrete row decisions
and the general information estimates. Printed reports only identify the
tested modules. None occurs as a mathematical hypothesis.
"""
from pathlib import Path
import argparse
import json
import os
import shutil
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import first_sector
import fixed_catalog
import interval_build
import kernel_batch as k
import sector_archive as archive
import sector_replay as common
from kernel_library import digest,verify
from record_replay import require

PHYSICAL=["UniformInformation","RectProved","SectorCore","FirstSector","SectorApplication"]
RESULTS=["ClosedRows1272To1352","RestoredRows","SectorResult","RestoredApplication"]
MORE=["RowParts","SplitBlocks","ActiveMatrix"]



BRIDGE = ["Projected", "ReachGeometry", "ReachLocation", "LightPurity", "SquareProved",
          "ClosedSmallProved", "ReachPhysical", "JoinedPurity"]


def generate_square(temp):
    """Regenerate the dependency of the analytic square, checking all 197 source hashes."""
    import square_replay
    directory=temp/"small"
    directory.mkdir()
    square_replay.generate(directory)
    names=k.cap_replay.check(directory,"square")
    require(len(names)==197 and names[-1]=="SmallProved","square archive")
    return names, directory/"CQC"


def conclude(temp, work, lib, additional=()):
    """Complete the purity criterion using the same numerical theorem as RestoredApplication."""
    import re
    pkg=work/"CQC"
    square,src=generate_square(temp)
    active=set()
    made=[]
    def visit(name):
        if (pkg/(name+".olean")).is_file():
            return
        require(name not in active,name)
        active.add(name)
        choices=[d/(name+".lean") for d in (src,HERE/"CQC",HERE.parent/"CQC")]
        files=[f for f in choices if f.is_file()]
        require(len(files)==1,("unavailable or multiple sources",name))
        body=files[0].read_text()
        for dep in re.findall(r"^import CQC\.(\w+)",body,re.M):
            visit(dep)
        common.build(name,body,work,lib)
        active.remove(name)
        made.append(name)
    for name in [*BRIDGE,*additional]:
        visit(name)
    require(set(square)<=set(made),"uncompiled square sources")
    print("Complete union and purity criterion verified with",len(made),"additional modules.")


def put(f,g):
    if g.exists():
        require(f.read_bytes()==g.read_bytes(),g.name)
    else:
        shutil.copyfile(f,g)


def prepare(dest):
    interval_build.prepare(dest,1307,1315)
    rows=k.archive(dest)
    first_sector.audit(first_sector.boxes(rows))
    require((HERE/"CQC/FirstSector.lean").read_text()==first_sector.lean(first_sector.boxes(rows)),
            "changed geometry")
    archive.inspect_rows(rows)
    folder=dest/"proof-documents"
    archive.emit(folder)
    for f in folder.glob("*.lean"):
        put(f,dest/"CQC"/f.name)
    for n in PHYSICAL+MORE+["SectorResult","RestoredApplication"]:
        put(HERE/"CQC"/(n+".lean"),dest/"CQC"/(n+".lean"))
    fixed=dest/"fixed"
    fixed.mkdir()
    fixed_catalog.generate(fixed,fixed_catalog.NAMES)
    for n in fixed_catalog.check(fixed,fixed_catalog.NAMES):
        src=fixed/"CQC"/(n+".lean")
        destfile=dest/"CQC"/src.name
        require(not destfile.exists(),destfile)
        os.link(src,destfile)
    square,src=generate_square(dest)
    for n in square:
        put(src/(n+".lean"),dest/"CQC"/(n+".lean"))
    for n in BRIDGE:
        put(HERE/"CQC"/(n+".lean"),dest/"CQC"/(n+".lean"))
    print("Prepared all inputs. Typecheck CQC.JoinedPurity in the new Lake project.")


def restore(temp, physics_digest, additional=()):
    lib=temp/"library"
    cfg=json.loads((HERE/"batches/cuts.json").read_bytes())
    verify(lib,cfg["revision"],cfg["digest"])
    work=temp/"integration"
    pkg=work/"CQC"
    pkg.mkdir(parents=True)
    for f in (lib/"CQC").glob("*.olean"):
        (pkg/f.name).symlink_to(f)
    ids=common.install(temp,work)
    k.load_blocks(work,lib)
    store=temp/"export"
    manifest=store/"receipts.json"
    require(digest(manifest)==archive.EXTRA,"additional arithmetic manifest")
    generated,plan,joined,segment=archive.inspect_rows(None)
    extra=json.loads(manifest.read_bytes())
    require(set(generated)==ids|common.LOCAL|common.OLD,"joint address list")
    for n,item in extra.items():
        src,obj,log=[store/"CQC"/(n+s) for s in (".lean",".olean",".txt")]
        require(digest(src)==item["source"] and digest(obj)==item["artifact"],n)
        require(plan[n]==(src.read_text(),log.read_text().strip()),n)
        k.cap_replay.validate_report(src,log.read_text())
        (pkg/obj.name).symlink_to(obj)
    physics=temp/"physics"
    prior=physics/"manifest.json"
    require(digest(prior)==physics_digest,"comparison manifest")
    completed=json.loads(prior.read_bytes())
    require(len(completed)==226 and all(n in completed for n in PHYSICAL),"physics closure")
    for n,(h,a,b) in completed.items():
        obj,log=[physics/"CQC"/(n+s) for s in (".olean",".txt")]
        require(digest(obj)==a and digest(log)==b,n)
        if n in PHYSICAL:
            require(digest(HERE/"CQC"/(n+".lean"))==h,n)
        (pkg/obj.name).symlink_to(obj)
    for n,s in zip(RESULTS,[segment,joined]+[(HERE/"CQC"/(m+".lean")).read_text()
                                          for m in RESULTS[2:]],strict=True):
        common.build(n,s,work,lib)
    print("Verified the all-rank measurement bound over 327 closed rectangles.")
    print("The full table still has 1426 addresses outside that set.")
    conclude(temp, work, lib, additional)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    cmd=ap.add_mutually_exclusive_group(required=True)
    cmd.add_argument("--prepare",type=Path)
    cmd.add_argument("--restore",nargs=2,metavar=("WORK","PHYSICS_DIGEST"))
    args=ap.parse_args()
    if args.prepare:
        prepare(args.prepare.resolve())
    else:
        restore(Path(args.restore[0]).resolve(),args.restore[1])
