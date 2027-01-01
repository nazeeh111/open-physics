"""Compare the article, the primary cover files and the proof selection."""
from pathlib import Path
import csv
import gzip
import hashlib
import json
import re
from fractions import Fraction

HERE=Path(__file__).resolve().parent
CERT=HERE.parent
ROOT=CERT.parent.parent
BASE=ROOT/"checks/cover"


def check(p,tag):
    if not p:
        raise ValueError(tag)


def main():
    pins={n:h for h,n in (s.split("  ") for s in (BASE/"inputs.sha256").read_text().splitlines())}
    items=[]
    for f in sorted((BASE/"tiles").glob("*.gz")):
        check(hashlib.sha256(f.read_bytes()).hexdigest()==pins["anc/tiles/"+f.name],f)
        items.extend(q for q,_ in json.load(gzip.open(f))["rectangles"])
    with (HERE/"reach.csv").open() as fh:
        source=list(csv.DictReader(fh))
    check(len(source)==len(items)==1753,"address count")
    for i,(a,b) in enumerate(zip(items,source,strict=True)):
        check(int(b["index"])==i and a==[int(b[k]) for k in ("left","right","bottom","top")],i)
    for path,column,count in [(CERT,"old",599),(CERT/"extended","new",734)]:
        ids=[i for i,b in enumerate(source) if b[column]=="1"]
        check(len(ids)==count and ids==json.loads((path/"radial.json").read_bytes())["ids"],path)
    selected=[b for b in source if b["new"]=="1"]
    commands=(ROOT/"paper/map.tex").read_text().splitlines()
    tiles=[v for v in commands if v.startswith(r"\tile{")]
    for zoom,block in [(False,tiles[:734]),(True,tiles[734:])]:
        need={}
        for q in selected:
            a,b,c,d=box=tuple(Fraction(q[k])/10**8 for k in ("left","right","bottom","top"))
            if zoom and (b<Fraction(165,1000) or a>Fraction(385,1000) or
                         d<Fraction(24,100) or c>Fraction(46,100)):
                continue
            need[q["index"]]=(box,"old" if q["old"]=="1" else "fresh")
        check(len(need)==len(block),"panel length")
        for line in block:
            x=tuple(map(Fraction,re.findall(r"\{([.\d]+)\}",line)))
            label=line.split("% ")[1]
            color=line.split("{")[1].split("}")[0]
            check(need.pop(label)==(x,color),label)
        check(not need,"omitted tile")
    print("All 1753 addresses, 599 and 734 selections and",len(tiles),"plotted rectangles match.")


if __name__=="__main__":
    main()
