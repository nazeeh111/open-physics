"""Reuse earlier subtrees and evaluate new ones on a single proved parse.

The reader equivalence and typed cell printer are from the physical
session. Here a subtree proved against the original text is transported
to that tree. Only the missing siblings get fresh numerical reductions.
"""
from pathlib import Path
from hashlib import sha256
from functools import lru_cache
import json
import re
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import disk_frontier as front
import kernel_batch as k
import sector_replay as replay
import typed_disk
from record_replay import require

PRIOR=json.loads((HERE/"batches/typed-inputs.json").read_bytes())
RAPID=frozenset()
for batch in ("fragments","repeat","fixouter","fixwide","fixseven"):
    more=json.loads((HERE/"batches"/(batch+"-inputs.json")).read_bytes())
    require(not set(more)&set(PRIOR),"duplicate partial address")
    require(all(0<=int(i)<992 and row["entries"] for i,row in more.items()),"missing prior proof")
    PRIOR.update(more)
    RAPID=RAPID|frozenset(map(int,more))
ACTIVE=frozenset(int(i) for i in PRIOR)


@lru_cache(maxsize=1)
def decoded():
    return typed_disk.load(HERE)


def previous(i,entry):
    p=PRIOR[str(i)]
    require(p["group"]==entry[0][1:],i)
    if not p["entries"]:
        return {}
    old=dict(front.make(i,entry,restored={},budget=164,prefix=30000))
    items={}
    for name,h,obj in p["entries"]:
        body=old[name]
        require(sha256(body.encode()).hexdigest()==h and name not in items,name)
        items[name]=dict(sha256=h,source=body,artifact=obj)
    return items


def make(i,entry):
    tag,ds=decoded()[i]
    require(entry[0]=="r"+tag and ds[1][1]==entry[2] and ds[0][1]==entry[3],i)
    root=f"ProofDisk{i:04d}"
    tree=root+"Part40000"
    # First prove the archived parse using complete, newline-terminated
    # blocks. All arithmetic in this row uses the same proven tree.
    from chunk_reader import units as readings
    yield from readings(i,ds)
    old=previous(i,entry)
    units=front.make(i,entry,restored=old,budget=63 if i in RAPID else 105,prefix=41000)
    node=f"(tests (Index.entry ({i} : Address)) value{i})"

    def adapt(s):
        return (s.replace("import CQC.RowParts","import CQC."+tree)
                 .replace("open Fragments\n","open Fragments Fragments.Parsed\n")
                 .replace(f"(work ({i} : Address))",node)
                 .replace("[true]","[]").replace("[true,","["))

    def check_paths(body):
        # Reconstruct the path from the declaration name independently.
        for bits,path in re.findall(r"theorem disk"+str(i)+r"at1([01]*) : .*?\.checked (\[.*?\]) :=",body):
            require(k.path(bits)==path,(i,bits,path))
        for path,left,right in re.findall(r"Test.join .*? (\[.*?\]) disk"+str(i)+r"at1([01]+) disk"+str(i)+r"at1([01]+)",body):
            require(left.endswith("0") and right==left[:-1]+"1" and path==k.path(left[:-1]),path)

    back=[]
    for name,body in units[:-1]:
        if name in old:
            require(old[name]["source"]==body,name)
            yield name,body
            for b in re.findall(r"^theorem disk"+str(i)+"at1([01]*) :",body,re.M):
                path=k.path(b)
                proof=f"disk{i}at1{b}"
                back.append((proof,f"fromOriginal{i}at1{b}",path))
        else:
            text=adapt(body)
            if i in RAPID:
                # Rewrite only newly scheduled tests. The theorem still
                # refers to the same decoded tree and the same path.
                require(text.count("  unfold Test.checked")==1,name)
                text="import CQC.FastTrials\n"+text.replace("  unfold Test.checked",
                    "  apply Fragments.Parsed.checked\n  unfold Test.checked")
            check_paths(text)
            yield name,text

    name,body=units[-1]
    require(name==root,root)
    header=body.split(f"theorem disk{i} :",1)[0]
    header=adapt(header)
    check_paths(header)
    bridge=[]
    for proof,alias,path in back:
        header,count=re.subn(r"\b"+proof+r"\b",alias,header)
        require(count==1,(i,proof,count))
        bridge.append(f"""private theorem {alias} : {node}.checked {path} :=
  (Fragments.Parsed.subtree (bits := {path}) reading{i}).mpr {proof}

""")
    mark="set_option maxHeartbeats 1600000000\n\n"
    require(header.count(mark)==1 and len(bridge)==len(old),i)
    header=header.replace(mark,mark+"".join(bridge))
    ns=k.iv.NS
    yield root,header+f"""theorem disk{i} : RowChecks.disk directions ({i} : Address) = true :=
  Fragments.Parsed.complete reading{i} disk{i}at1

end {ns}
#print axioms {ns}.disk{i}
"""


def install(lib,out,items):
    body=(HERE/"CQC/ParsedDisk.lean").read_text()
    replay.build("ParsedDisk",body,out,lib)
    replay.build("ReadChunks",(HERE/"CQC/ReadChunks.lean").read_text(),out,lib)
    if any(i in RAPID for i,entry in items):
        for m in ("ContactCheckpoint","ProbeSplit","HorizontalDyadic","HorizontalSigns",
                  "HorizontalRoll","HorizontalProbe","FastTrials"):
            replay.build(m,(HERE/"CQC"/(m+".lean")).read_text(),out,lib)
    saved={}
    for i,entry in items:
        prior=PRIOR[str(i)]
        old=previous(i,entry)
        if old:
            key=prior["cache"]
            require(re.fullmatch(r"cqc-results-\d+-\d+-1",key),key)
            src=out.parent/"cached"/key
            require(k.kernel_library.digest(src/"receipts.json")==prior["manifest"],key)
            for n,rec in old.items():
                f,o,t=[src/"CQC"/(n+s) for s in (".lean",".olean",".txt")]
                require(all(p.is_file() and not p.is_symlink() for p in (f,o,t)),n)
                require(f.read_text()==rec["source"] and k.kernel_library.digest(o)==rec["artifact"],n)
                k.cap_replay.validate_report(f,t.read_text())
                (out/"CQC"/o.name).symlink_to(o)
                require(n not in saved,n)
                saved[n]=rec
        extra=prior.get("blocks")
        if extra:
            key=extra["cache"]
            require(re.fullmatch(r"cqc-results-\d+-\d+-1",key),key)
            src=out.parent/"cached"/key
            require(k.kernel_library.digest(src/"receipts.json")==extra["manifest"],key)
            table=json.loads((src/"receipts.json").read_bytes())
            require(len(table)==extra["count"],key)
            for n,r in table.items():
                require(re.fullmatch(f"ProofDisk{i:04d}Part42[0-9]{{3}}",n),n)
                f,o,t=[src/"CQC"/(n+s) for s in (".lean",".olean",".txt")]
                require(all(p.is_file() and not p.is_symlink() for p in (f,o,t)),n)
                require(k.kernel_library.digest(f)==r["source"],n)
                require(k.kernel_library.digest(o)==r["artifact"],n)
                require(t.read_text().strip()==r["report"],n)
                k.cap_replay.validate_report(f,t.read_text())
                (out/"CQC"/o.name).symlink_to(o)
                require(n not in saved,n)
                saved[n]=dict(artifact=r["artifact"],source=f.read_text())
    return saved
