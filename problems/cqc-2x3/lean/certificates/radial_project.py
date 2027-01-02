"""Join a specified set of closed row decisions to the all-rank theorem.

For a portable check use --prepare with a fresh directory, then compile
CQC.RadialRelease there. The --join mode reuses previously compiled
imports on the same platform. Neither Python output nor a file digest
is a premise of the Lean theorem.
"""
from pathlib import Path
from fractions import Fraction
from hashlib import sha256
import argparse
import json
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import kernel_batch as k
import proof_export
import radial_release as release
import rebuild_rows
import radial_library as imports
import regional_sources
import row_snapshot as ledger
import sector_archive as first
import sector_project as sector
import sector_replay as common
from kernel_library import digest
from record_replay import require


def modules(ids):
    result=["RadialSelection","RadialArea","CheckedSelection"]
    if set(range(1272,1753))<=set(ids):
        result.append("ClosedRows1272To1753")
    return result+["RadialRelease"]


def selected(folder=HERE, data=None):
    if data is None:
        data, _ = ledger.inspect(folder/"radial-proofs.json.gz")
    else:
        ledger.inspect_data(data)
    base,_,_,_ = first.inspect_rows(None)
    packet = json.loads((folder/"radial.json").read_bytes())
    ids = packet["ids"]
    require(sorted(set(ids))==ids and set(base) <= set(ids), "selection")
    add = sorted(set(ids)-set(base))
    require(add and set(add)<=set(data["pairs"]), "incomplete numerical proof")
    require(set(data["earlier"])==common.OLD, "previous addresses")
    files = proof_export.closure(data,add)
    jobs = {data["proofs"][n]["job"] for n in files}
    caches = {c["job"]:c for c in data["caches"] if c["job"] in jobs}
    require(set(caches)==jobs, "missing compiled source")
    require(all(re.fullmatch("[0-9a-f]{64}",h) for h in files.values()),"object hash")
    return packet,data,add,files,caches


def make(rows, ids, target, dest):
    """Emit readable sources and their checksums. No Lean compilation takes place."""
    sources = release.sources(rows,ids,Fraction(target))
    packet = dict(ids=ids,purity=target,sources={n:sha256(s.encode()).hexdigest()
                                             for n,s in sources.items()})
    ledger.write(dest/"radial.json",json.dumps(packet,indent=1,sort_keys=True)+"\n")
    for n,s in sources.items():
        ledger.write(dest/(n+".lean"),s)
    print("Prepared",len(ids),"addresses, target purity",target)


def inspect(folder=HERE):
    p = json.loads((folder/"radial.json").read_bytes())
    ids = p["ids"]
    require(ids==sorted(set(ids)), "selection")
    release_names=modules(ids)
    files = {}
    require(set(p["sources"])==set(release_names), "release modules")
    for n in release_names:
        path = folder/"CQC"/(n+".lean")
        require(digest(path)==p["sources"][n],n)
        files[n] = path.read_text()
    require(files["CheckedSelection"]==release.aggregate(ids), "joint source")
    return files


def prepare(dest):
    """Generate every source including all raw row data. Current proof binaries are not used."""
    packet,data,add,files,cache = selected()
    regional_sources.prepare(dest)
    regional_sources.report(dest)
    src = dest/"CQC"
    rows = k.archive(dest)
    rebuild_rows.check(dest,data)
    fresh = release.sources(rows,packet["ids"],Fraction(packet["purity"]))
    require(fresh==inspect(), "source regeneration")
    for n in files:
        q = data["proofs"][n]
        path = src/(n+".lean")
        ledger.write(path,q["source"])
        require(digest(path)==q["sha256"],n)
        k.cap_replay.validate_report(path,q["report"])
    for n in [*ledger.readers(data,files), *modules(packet["ids"])]:
        sector.put(HERE/"CQC"/(n+".lean"),src/(n+".lean"))
    record = graph(src, "RadialRelease")
    require(set(files)<=set(record) and set(modules(packet["ids"]))<=set(record),"missing dependency")
    ledger.write(dest/"radial-source.sha256","".join(
        h+"  CQC/"+n+".lean\n" for n,h in sorted(record.items())))
    print("All",len(record),"source modules located, including",len(files),"additional decisions.")
    print("Now typecheck CQC.RadialRelease in the new Lake project.")


def graph(src, name):
    """Identify missing imports before a clean build. Only source files are inspected."""
    visiting,done=set(),{}
    def visit(n):
        if n in done:
            return
        require(n not in visiting,("cyclic import",n))
        visiting.add(n)
        f=src/(n+".lean")
        require(f.is_file() and not f.is_symlink(),("missing source",n))
        for d in re.findall(r"^import CQC\.(\w+)",f.read_text(),re.M):
            visit(d)
        visiting.remove(n)
        done[n]=digest(f)
    visit(name)
    return done


def link(data,files,caches,storage,pkg):
    """Authenticate each input against the immutable runner manifest and the public ledger."""
    linked=set()
    for job,c in sorted(caches.items()):
        d = storage/c["key"]
        manifest = d/"receipts.json"
        require(digest(manifest)==c["digest"],c["key"])
        recs=json.loads(manifest.read_bytes())
        require(set(recs)=={n for n,q in data["proofs"].items() if q["job"]==job},job)
        picked = set(recs).intersection(files)
        require(picked and picked.isdisjoint(linked),job)
        for n in sorted(picked):
            item=recs[n]
            q=data["proofs"][n]
            src,obj,log=[d/"CQC"/(n+suffix) for suffix in (".lean",".olean",".txt")]
            require(all(x.is_file() and not x.is_symlink() for x in (src,obj,log)),n)
            require(q["job"]==job and src.read_text()==q["source"],n)
            require(digest(src)==item["source"]==q["sha256"],n)
            require(digest(obj)==item["artifact"]==files[n],n)
            require(log.read_text().strip()==item["report"]==q["report"],n)
            k.cap_replay.validate_report(src,log.read_text())
            (pkg/obj.name).symlink_to(obj)
        linked.update(picked)
        print("Matched",c["key"],len(picked),"objects",flush=True)
    require(linked==set(files),"coverage")


def join(temp,pin):
    packet,data,add,files,caches=selected()
    sources=inspect()
    imports.install(temp,pin)
    work,lib=temp/"integration",temp/"library"
    link(data,files,caches,temp/"cached",work/"CQC")
    readers=ledger.readers(data,files)
    for n in readers:
        common.build(n,(HERE/"CQC"/(n+".lean")).read_text(),work,lib)
    for n in sources:
        common.build(n,sources[n],work,lib)
    imports.audit(work,lib,readers+list(sources))
    print("Accepted",len(packet["ids"]),"distinct rows together.")
    print("Purity at most",packet["purity"],"including all ranks and arbitrary local frames.")
    print("Remaining rows",1753-len(packet["ids"]))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    op=parser.add_mutually_exclusive_group(required=True)
    op.add_argument("--prepare",type=Path,metavar="NEW_DIRECTORY")
    op.add_argument("--join",nargs=2,metavar=("WORK","RADIAL_LIBRARY"))
    op.add_argument("--check",action="store_true")
    args=parser.parse_args()
    if args.prepare:
        prepare(args.prepare.resolve())
    elif args.join:
        join(Path(args.join[0]).resolve(),args.join[1])
    else:
        packet,data,add,files,caches=selected()
        inspect()
        print(len(packet["ids"]),"addresses and",len(files),"additional sources.")
        print("No compiler was run.")
