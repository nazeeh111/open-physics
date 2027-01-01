"""Closed endpoint of the 599-address purity proof.

The collaborating physical session supplied RadialOptimal, RadialLimit,
RadialClosure and RadialClosedRelease. The last module checks the one
relevant corner using only the original index and the numerical release.
Run --prepare with an unused directory and build CQC.RadialSharp there.
"""
from pathlib import Path
import argparse
import sys
import re
import json

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import radial_project as project
from record_replay import require

ORDER=["RadialOptimal","RadialLimit","RadialClosure","RadialClosedRelease","RadialSharp"]


def sources():
    data=json.loads((HERE/"radial.json").read_bytes())
    require(len(data["ids"])==599 and data["purity"]=="141/250","use the 599-row revision")
    require(47 not in data["ids"] and "1282564733503297" in project.inspect()["RadialSelection"],
            "selection cutoff")
    out={}
    for n in ORDER:
        s=(HERE/"CQC"/(n+".lean")).read_text()
        deps=set(re.findall(r"^import CQC\.(\w+)$",s,re.M))
        require(deps and deps<=set(out)|{"RadialBands","RadialPhysical","RadialRelease"},n)
        require(not re.search(r"\b(sorry|admit|sorryAx|native_decide|unsafe|axiom|ofReduceBool|"
                              r"ofReduceNat|implemented_by|extern)\b",s),n)
        out[n]=s
    return out


def prepare(dest):
    terms=sources()
    project.prepare(dest)
    for n,s in terms.items():
        project.ledger.write(dest/"CQC"/(n+".lean"),s)
    hashes=project.graph(dest/"CQC","RadialSharp")
    require(set(ORDER)<=set(hashes),"closed endpoint")
    project.ledger.write(dest/"closed-source.sha256","".join(
        h+"  CQC/"+n+".lean\n" for n,h in sorted(hashes.items())))
    print("Prepared",len(hashes),"modules. Build CQC.RadialSharp to verify the exact result.")


def join(temp,pin):
    terms=sources()
    project.join(temp,pin)
    work,lib=temp/"integration",temp/"library"
    for n,s in terms.items():
        project.common.build(n,s,work,lib)
    project.imports.audit(work,lib,ORDER)
    print("ENDPOINT 11282564733503297/20000000000000000 with 104 interior rows.")
    print("SHARP geometric cutoff at the ordered lower corner of rectangle 47.")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    m=ap.add_mutually_exclusive_group(required=True)
    m.add_argument("--prepare",type=Path)
    m.add_argument("--join",nargs=2,metavar=("TEMP","LIBRARY_DIGEST"))
    m.add_argument("--check",action="store_true")
    p=ap.parse_args()
    if p.prepare:
        prepare(p.prepare.resolve())
    elif p.join:
        join(Path(p.join[0]).resolve(),p.join[1])
    else:
        print("Checked the sources for",list(sources()),"without compiling them.")
