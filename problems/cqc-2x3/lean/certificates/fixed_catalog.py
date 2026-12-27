"""Generate and check a reproducible subset or the full comparison catalogue.

Run from the pinned project under lake env. No proof relies on the
generator, the SHA-256 list, or a floating point calculation.
"""
import argparse
from pathlib import Path
import sys
import json
import shutil

sys.path.insert(0,str(Path(__file__).resolve().parent))
from cap_replay import DATA, HERE, ROOT, hash_source, require, run
sys.path.insert(0,str(DATA))
sys.path.insert(0,str(ROOT/"gram"))
import rectgram
import rectparts
import rectscreen
import rectlibrary
import rectslots
import rectfinal
import rectreadback
import rectcatalog
import rectbank

ARCHIVES=DATA/"grams"
NAMES=rectgram.NAMES


def inputs():
    hashes={rel:h for h,rel in (line.split() for line in
            (HERE/"rectangle-input.sha256").read_text().splitlines())}
    files={p.name for p in ARCHIVES.glob('*.gz')}
    require(len(hashes)==len(NAMES)==77 and files==set(hashes)=={n+'.gz' for n in NAMES},
            "the archive names have changed")
    for rel,h in hashes.items():
        require(hash_source(ARCHIVES/rel)==h,"the archive has changed: "+rel)
    cat=ROOT/"CQC"/"RectCatalog.lean"
    require(cat.read_text()==rectcatalog.source(ARCHIVES),"the Lean catalogue has changed")
    rectreadback.read(cat,ARCHIVES)


def grouped(selected):
    groups=rectfinal.partition()
    return {g:ts for g,ts in groups.items() if set(ts).intersection(selected)}


def closure(selected):
    group=grouped(selected)
    return [t for t in NAMES if any(t in tags for tags in group.values())]


def order(selected):
    return (["RectLibrary"+str(j) for j in range(10)]+["RectSlotView"]+
            ["RectSlotPart"+str(j) for j in range(5)]+["RectSlotSum",
            "PackedPatterns","RectBank","RectMultipliers","RectReconstruct"]+
            [p+tag for tag in selected for p in ("RectGram","RectScreen")]+
            [p+g for g in grouped(selected) for p in ("RectPrice","RectComplete")])


def shared(dest,library):
    for n in ("PackedPatterns","RectReconstruct"):
        shutil.copyfile(HERE/"CQC"/(n+'.lean'),dest/"CQC"/(n+'.lean'))
    rectbank.generate(dest,library)


def generate(dest,selected):
    require(selected==closure(selected),'run all members of each selected group')
    inputs()
    rectlibrary.source(dest)
    rectslots.generate(dest)
    library=json.loads((dest/'units.json').read_bytes())
    shared(dest,library)
    for group,tags in grouped(selected).items():
        proposals={}
        for name in tags:
            data=rectgram.load(ARCHIVES/(name+'.gz'))
            rectgram.generate(dest,data)
            rectscreen.generate(dest,data)
            proposals[name]=rectfinal.proposal(dest,data,library)
        rectfinal.generate(dest,group,proposals)


def check(dest,selected):
    records=(HERE/"fixed-source.sha256").read_text().splitlines()
    expected={name:sha for sha,name in (line.split() for line in records)}
    require(len(records)==len(expected)==209 and
            set(expected)=={n+'.lean' for n in order(NAMES)},"manifest paths")
    generated={p.name for p in (dest/"CQC").glob("*.lean")}
    modules=order(selected)
    require(generated=={q+'.lean' for q in modules},"unexpected generated files")
    for name in generated:
        require(hash_source(dest/"CQC"/name)==expected[name],"different Lean source: "+name)
    print("Reproduced",len(modules),"modules for",len(selected),"comparisons.",flush=True)
    return modules


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path,help="new location for the isolated verification")
    p.add_argument("--only",nargs='+',choices=NAMES,metavar="CASE",help="a subset such as B01 T01 U01")
    p.add_argument("--generate-only",action='store_true')
    args=p.parse_args()
    include=args.only or NAMES
    require(len(set(include))==len(include),"duplicate case")
    selected=closure(include)
    if len(selected)>len(include):
        print("Including all comparisons in the selected groups:", *selected)
    dest=args.directory.resolve()
    dest.mkdir(parents=True,exist_ok=False)
    generate(dest,selected)
    modules=check(dest,selected)
    if not args.generate_only:
        run(dest,modules,"RectProved" if selected==NAMES else None)


if __name__=="__main__":
    main()
