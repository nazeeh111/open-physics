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
    with (HERE/"coverage.csv").open() as fh:
        source=list(csv.DictReader(fh))
    check(len(source)==len(items)==1753,"address count")
    for i,(a,b) in enumerate(zip(items,source,strict=True)):
        check(int(b["index"])==i and a==[int(b[k]) for k in ("left","right","bottom","top")],i)
    for path,column,count in [(CERT/"extended","old",734),(CERT/"current","new",1049)]:
        ids=[i for i,b in enumerate(source) if b[column]=="1"]
        check(len(ids)==count and ids==json.loads((path/"radial.json").read_bytes())["ids"],path)
    chosen=[int(b["index"]) for b in source if b["new"]=="1"]
    mod=(CERT/"current/CQC/CurrentRows.lean").read_text()
    matches=re.findall(r"^  apply step (\d+) Checked\.matrix(\d+) Checked\.disk(\d+)$",mod,re.M)
    check(matches==[(str(i),)*3 for i in chosen],"matrix and disk at every index")
    selected=[b for b in source if b["new"]=="1"]
    commands=(ROOT/"paper/coverage-map.tex").read_text().splitlines()
    tiles=[v for v in commands if v.startswith(r"\tile{")]
    for zoom,block in [(False,tiles[:1049]),(True,tiles[1049:])]:
        need={}
        for q in selected:
            a,b,c,d=box=tuple(Fraction(q[k])/10**8 for k in ("left","right","bottom","top"))
            if zoom and (b<Fraction(17,100) or a>Fraction(43,100) or
                         d<Fraction(31,100) or c>Fraction(57,100)):
                continue
            need[q["index"]]=(box,"old" if q["old"]=="1" else "fresh")
        check(len(need)==len(block),"panel length")
        for line in block:
            x=tuple(map(Fraction,re.findall(r"\{([.\d]+)\}",line)))
            label=line.split("% ")[1]
            color=line.split("{")[1].split("}")[0]
            check(need.pop(label)==(x,color),label)
        check(not need,"omitted tile")
    print("All 1753 addresses, 734 and 1049 selections and",len(tiles),"plotted rectangles match.")


if __name__=="__main__":
    main()
