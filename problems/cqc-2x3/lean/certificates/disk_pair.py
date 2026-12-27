"""Rebuild a direct kernel test on a pair of text subdivisions.

Both raw strings are the entries in the published archive. Every proof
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
    for b,name in [(0,"Front"),(1,"Back")]:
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

{HEADER}
def {label} : Direction :=
  ⟨{tight}, {text}⟩

theorem {label}_ok : {label}.run r{record} {flag} = true := by
  decide +kernel

#print axioms {label}_ok

end {NAMESPACE}
"""
    source = f"""import CQC.{root}Front
import CQC.{root}Back

{HEADER}
def pair{record} : PairProof :=
  ⟨direction{record}Back, some direction{record}Front⟩

theorem pair{record}_ok : pair{record}.run r{record} = true := by
  change (direction{record}Back.run r{record} true &&
    direction{record}Front.run r{record} false) = true
  rw [Bool.and_eq_true]
  exact ⟨direction{record}Back_ok, direction{record}Front_ok⟩

theorem rows{record} : Fifth.twoRows r{record} = true := by
  decide +kernel

theorem disk{record} : r{record}.Throughout Entry.Supports :=
  PairProof.valid (fun _ => rows{record}) pair{record}_ok

#print axioms pair{record}_ok
#print axioms rows{record}
#print axioms disk{record}

end {NAMESPACE}
"""
    result[root] = source
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path)
    p.add_argument("record",help="unrestricted record, e.g. U01_0011")
    p.add_argument("--generate-only",action="store_true")
    args=p.parse_args()
    dest=args.directory.resolve()
    _,terms=archive.prepare(dest,"U")
    archive.require((args.record,0) in terms and (args.record,1) in terms,"unrecognized record")
    source=modules(args.record,terms)
    for name,text in source.items():
        (dest/"CQC"/(name+".lean")).write_text(text)
    if args.record=="U01_0011":
        for name,text in source.items():
            recorded=HERE/"CQC"/(name+".lean")
            archive.require(recorded.read_bytes()==text.encode(), "changed source for "+name)
        print("Reproduced three checked inputs for U01_0011.",flush=True)
    if not args.generate_only:
        archive.cap_replay.run(dest,["Record"+args.record[:3],*source],None)
        if args.record=="U01_0011":
            expected=HERE/"disk-u01-0011-axioms.txt"
            archive.require((dest/"reports.txt").read_bytes()==expected.read_bytes(),
                            "U01_0011 dependency report differs")


if __name__=="__main__":
    main()
