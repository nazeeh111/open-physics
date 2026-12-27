"""Rebuild a direct kernel test on the recorded text subdivisions.

The raw strings are the entries in the published archive. Every proof
must be checked by Lean, including the conversion from text to a tree.
"""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))

import disk_archive as archive

HEADER = """set_option maxHeartbeats 320000000
set_option maxRecDepth 65536
namespace CQC.Cover.Boxes.Recorded.Sweep
"""
NAMESPACE = "CQC.Cover.Boxes.Recorded.Sweep"


def modules(record, terms):
    group = record[:3]
    root = "DiskPair"+record
    result = {}
    tail = record.startswith("T")
    checks = [(1,"Back")] if tail else [(0,"Front"),(1,"Back")]
    header = HEADER.replace("320000000","900000000") if tail else HEADER
    for b,name in checks:
        mode,path,count = terms[record,b]
        raw = path.read_text()
        archive.require(count>0 and path.name==f"{record}-{b}.tree",path)
        text = json.dumps(raw,ensure_ascii=True)
        archive.require(json.loads(text)==raw and raw.isascii(),"text literal")
        key = record+name
        label = "direction"+key
        flag = str(bool(b)).lower()
        tight = str(mode=="tight").lower()
        result[root+name] = f"""import CQC.Record{group}
import CQC.DiskCollection

{header}
def {label} : Direction :=
  ⟨{tight}, {text}⟩

theorem {label}_ok : {label}.run r{record} {flag} = true := by
  decide +kernel

#print axioms {label}_ok

end {NAMESPACE}
"""
    if record.startswith("U"):
        application = f"""theorem rows{record} : Fifth.twoRows r{record} = true := by
  decide +kernel

theorem disk{record} : r{record}.Throughout Entry.Supports :=
  PairProof.valid (fun _ => rows{record}) pair{record}_ok

#print axioms pair{record}_ok
#print axioms rows{record}
#print axioms disk{record}

"""
    else:
        archive.require(tail or record.startswith("B"),"type of disk trial")
        kind = "tail" if tail else "bounded"
        application = f"""theorem disk{record} : r{record}.Throughout Entry.Supports := by
  refine PairProof.valid ?_ pair{record}_ok
  change Kind.{kind} = Kind.unrestricted → _
  intro h
  cases h

#print axioms pair{record}_ok
#print axioms disk{record}

"""
    imports = "\n".join("import CQC."+name for name in result)
    forward = "none" if tail else "some direction"+record+"Front"
    condition = "decide (r"+record+".kind = .tail)" if tail else (
        f"direction{record}Front.run r{record} false")
    reduction = "by decide +kernel" if tail else "direction"+record+"Front_ok"
    source = f"""{imports}

{header}
def pair{record} : PairProof :=
  ⟨direction{record}Back, {forward}⟩

theorem pair{record}_ok : pair{record}.run r{record} = true := by
  change (direction{record}Back.run r{record} true &&
    {condition}) = true
  rw [Bool.and_eq_true]
  exact ⟨direction{record}Back_ok, {reduction}⟩

{application}end {NAMESPACE}
"""
    result[root] = source
    return result


REPORTS = {"U01_0011": "disk-u01-0011-axioms.txt",
           "B01_0073": "disk-b01-0073-axioms.txt"}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path)
    p.add_argument("record",help="e.g. B01_0073, T02_0008 or U01_0011")
    p.add_argument("--generate-only",action="store_true")
    args=p.parse_args()
    dest=args.directory.resolve()
    if not args.record.startswith(("U","B","T")):
        p.error("choose a B, T or U record")
    _,terms=archive.prepare(dest,args.record[0])
    archive.require((args.record,1) in terms,"unrecognized record")
    source=modules(args.record,terms)
    for name,text in source.items():
        (dest/"CQC"/(name+".lean")).write_text(text)
    if args.record in REPORTS:
        for name,text in source.items():
            recorded=HERE/"CQC"/(name+".lean")
            archive.require(recorded.read_bytes()==text.encode(), "changed source for "+name)
        print(f"Reproduced {len(source)} checked inputs for {args.record}.",flush=True)
    if not args.generate_only:
        archive.cap_replay.run(dest,["Record"+args.record[:3],*source],None)
        if args.record in REPORTS:
            expected=HERE/REPORTS[args.record]
            archive.require((dest/"reports.txt").read_bytes()==expected.read_bytes(),
                            args.record+" dependency report differs")


if __name__=="__main__":
    main()
