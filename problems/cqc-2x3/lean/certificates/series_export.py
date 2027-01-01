"""Convert the 1190 proof checked by run 53162804330 to the shared ledger format.

This is a consistency and packaging step. No theorem is proved here.
No cached file is needed for a source build with series_complete.py.
"""
from pathlib import Path
import json
import shutil
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import series_complete as full
import kernel_batch as k
from kernel_library import digest
from record_replay import require
from collect_batch import collect

HEADERS="f79febf7c57ab1de945f650aaa446bc55c0f324cbec095d2d5084df3a3f17035"


def package(temp):
    conf=json.loads((HERE/"batches/series.json").read_bytes())
    index=full.b.INDEX
    require(conf["addresses"]==[index] and conf["bins"]==1 and index==1190,"assignment")
    print("ASSIGNED",json.dumps([index]),flush=True)
    entry=full.generate(temp)
    plan=full.files(entry)
    regular=dict(k.modules(index,entry))
    require({n:s for n,s in plan.items() if n not in full.b.UNITS}==regular,"ordinary inputs")
    out=temp/"verified"
    (out/"CQC").mkdir(parents=True)
    saved={}
    previous=set(full.b.UNITS)|{"ProofMatrix1190Part50000","SeriesPilotMatrix","SeriesPilotDisk"}
    for directory,pin,count in [("series",full.PILOT,21),("suffix",full.SUFFIX,98),("headers",HEADERS,4)]:
        src=temp/directory
        require(digest(src/"manifest.json")==pin,directory)
        data=json.loads((src/"manifest.json").read_bytes())
        require(len(data)==count,directory)
        if directory=="headers":
            require(set(data)==set(full.b.UNITS)|{"ProofMatrix1190Part50000"},"interface set")
        for n,item in data.items():
            if directory=="series" and n in previous:
                continue
            require(n not in saved and n in plan,n)
            a,b,c=[src/"CQC"/(n+ext) for ext in (".lean",".olean",".txt")]
            require(all(p.is_file() and not p.is_symlink() for p in (a,b,c)),n)
            require(digest(a)==item["source"] and a.read_text()==plan[n],n)
            require(digest(b)==item["object"] and c.read_text().strip()==item["report"],n)
            k.cap_replay.validate_report(a,c.read_text())
            saved[n]=item
            if n in regular:
                for f in (a,b,c):
                    target=out/"CQC"/f.name
                    shutil.copyfile(f,target)
                    require(digest(target)==digest(f),n)
    require(set(saved)==set(plan) and len(saved)==117 and len(regular)==114,"inventory")
    with (out/"accepted.jsonl").open("x") as log:
        for n in regular:
            rec=saved[n]
            text=json.dumps(dict(name=n,address=index,label=entry[0],source=rec["source"],
                artifact=rec["object"],report=rec["report"],seconds=rec["seconds"]),
                sort_keys=True,ensure_ascii=True)
            print("ACCEPT "+text,flush=True)
            log.write(text+"\n")
    collect(out,temp/"export")


if __name__=="__main__":
    package(Path(sys.argv[1]).resolve())
