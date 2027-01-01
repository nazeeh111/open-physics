"""Prepare the portable source build for the product estimate on 327 rectangles.

The final manifest covers every generated file, without timestamps or
absolute paths. Use it to compare two independent preparations. It is
never consulted by the Lean theorem.
"""
from pathlib import Path
from hashlib import sha256,file_digest
import argparse
import re
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import sector_project as project
from radial_library import BRIDGE
from record_replay import require


def prepare(dest):
    project.prepare(dest)
    for n in ["StripGeometry",*BRIDGE]:
        project.put(HERE/"CQC"/(n+".lean"),dest/"CQC"/(n+".lean"))


def report(dest):
    hashes={}
    for f in sorted(dest.rglob("*")):
        require(not f.is_symlink(),f)
        if f.is_dir():
            continue
        require(f.is_file(),f)
        with f.open("rb") as stream:
            hashes[f.relative_to(dest).as_posix()]=file_digest(stream,"sha256").hexdigest()

    def show(label,items):
        text="".join(hashes[n]+"  "+n+"\n" for n in sorted(items))
        print(label,len(items),sha256(text.encode()).hexdigest(),flush=True)

    for sub in ["CQC/","fixed/","small/","proof-documents/","plans/"]:
        show(sub,[n for n in hashes if n.startswith(sub)])

    def closure(name):
        active=set()
        checked=set()
        def visit(n):
            if n in checked:
                return
            require(n not in active and "CQC/"+n+".lean" in hashes,n)
            active.add(n)
            f=dest/"CQC"/(n+".lean")
            with f.open() as stream:
                for line in stream:
                    if not line.strip():
                        continue
                    if not line.startswith("import "):
                        break
                    for d in re.findall(r"\bCQC\.(\w+)",line):
                        visit(d)
            active.remove(n)
            checked.add(n)
        visit(name)
        return {"CQC/"+n+".lean" for n in checked}

    old=closure("JoinedPurity")
    new=closure("RadialExisting")|closure("RadialBands")
    require(len(old)==2798 and len(new)==2825 and old<=new,"import graph")
    show("PURITY",old)
    show("PRODUCT",new)
    show("FULL",hashes)
    print("For the numerical proof compile CQC.RadialExisting in this new project.")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--prepare",type=Path)
    mode.add_argument("--inspect",type=Path)
    args=p.parse_args()
    dest=(args.prepare or args.inspect).resolve()
    if args.prepare:
        prepare(dest)
    report(dest)
