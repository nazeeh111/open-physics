"""Join a variable-size cover of the remaining disk tests, using only genuine siblings.

The workload estimate changes file boundaries. Neither an estimate nor a
saved compiler report supplies the proof of a Boolean leaf in Lean.
"""
from pathlib import Path
from functools import lru_cache
from hashlib import sha256
import gzip
import json
import re
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import kernel_batch as k
from record_replay import require

SCHEDULE=json.loads((HERE/"batches/frontier.json").read_bytes())
OPEN=frozenset(SCHEDULE["addresses"])


@lru_cache(maxsize=1)
def prior():
    """Only proof modules still needed by the new rows are retained here."""
    with gzip.open(HERE/"batches/frontier-source.json.gz","rt") as f:
        return json.load(f)


def link(out,group):
    previous={}
    for n,rec in prior().items():
        if int(n[9:13]) not in group:
            continue
        key=rec["key"]
        require(re.fullmatch(r"ProofDisk\d{4}Part\d+",n),n)
        require(re.fullmatch(r"cqc-results-\d+-\d+-1",key),key)
        base=out.parent/"cached"/key
        require(k.kernel_library.digest(base/"receipts.json")==rec["manifest"],key)
        obj,src,log=(base/"CQC"/(n+suffix) for suffix in (".olean",".lean",".txt"))
        require(all(p.is_file() and not p.is_symlink() for p in (obj,src,log)),n)
        require(k.kernel_library.digest(obj)==rec["artifact"],n)
        require(src.read_text()==rec["source"],n)
        k.cap_replay.validate_report(src,log.read_text())
        (out/"CQC"/obj.name).symlink_to(obj)
        previous[n]=rec
    return previous


def tickets(entry):
    result={}
    def parse(stream,path):
        line=next(stream).split()
        if line[0]=="p":
            result[path]=line
        else:
            require(line in (["x"],["z"],["u"]),line)
            parse(stream,path+"0")
            parse(stream,path+"1")
    for root, text in zip(("10","11"),entry[2:]):
        if text is None:
            result[root]=None
        else:
            stream=iter(text.splitlines())
            parse(stream,root)
            require(next(stream,None) is None,"trailing disk data")
    return result


def cost(tag):
    if tag is None:
        return 0
    order=int(tag[1])
    rule=tag[4:] if tag[2]=="P" else tag[2:]
    if rule[0]=="M":
        return 47 if max(order,int(rule[2]),int(rule[3]))<=34 else 78
    if rule[0] in ("N","G"):
        degree=int(rule[2])
        return 29 if degree<=23 else 44 if degree<=44 else 72
    if rule[0]=="F":
        return 9 if order<=36 else 13 if order<=55 else 19
    return 20


def make(i, entry, *, restored=None, budget=100, prefix=20000):
    if restored is None:
        require(i in OPEN and entry[0][1]=="U",i)
        old=prior()
    else:
        require((i in OPEN and entry[0][1]=="U") or (0<=i<992 and entry[0][1]=="B"),i)
        old=restored
    require(type(budget) is int and budget>=1 and type(prefix) is int and prefix>=0,i)
    name=f"ProofDisk{i:04d}"
    sig=f"disk{i}at"
    node=f"(work ({i} : Address))"
    ns=k.iv.NS
    done={}
    units=[]
    for key,record in sorted(old.items()):
        if not key.startswith(name+"Part"):
            continue
        src=record["source"]
        require(sha256(src.encode()).hexdigest()==record["sha256"], key)
        units.append((key,src))
        for bits in re.findall("^theorem "+sig+r"([01]+) :",src,re.M):
            require(all(not bits.startswith(b) and not b.startswith(bits) for b in done),bits)
            require(f"{node}.checked {k.path(bits)}" in src,bits)
            done[bits]=key
    require(set(done.values())=={n for n,_ in units},i)
    earlier=len(units)
    leaves=tickets(entry)
    header=f"""import CQC.RowParts

namespace {ns}
open Fragments
set_option maxRecDepth 131072
set_option maxHeartbeats 1600000000

"""
    footer="\nend "+ns+"\n"
    combine=[]
    used=set()
    frontier=[]

    def visit(b, sub):
        require(sub,(i,b))
        decl=sig+b
        if b in done:
            used.add(b)
            frontier.append(b)
            return decl
        if ((len(sub)==1 or sum(cost(leaves[p]) for p in sub)<=budget)
                and not any(path.startswith(b) for path in done)):
            frontier.append(b)
            unit=name+"Part"+str(prefix+len(units)-earlier)
            text=(header+f"theorem {decl} : {node}.checked {k.path(b)} := by\n"
                  "  unfold Test.checked\n  decide +kernel\n"+footer+
                  f"#print axioms {ns}.{decl}\n")
            units.append((unit,text))
            return decl
        require(b not in sub,("past leaf",b))
        left,right=(visit(b+d,[p for p in sub if p.startswith(b+d)]) for d in "01")
        combine.append(f"private theorem {decl} : {node}.checked {k.path(b)} :=\n"
                       f"  Test.join {node} {k.path(b)} {left} {right}\n\n")
        return decl

    root=visit("1",list(leaves))
    require(set(done)==used and len(combine)+1==len(frontier),i)
    require(len(set(n for n,_ in units))==len(units),i)
    require(all(sum(p.startswith(b) for b in frontier)==1 for p in leaves),i)
    final="".join("import CQC."+n+"\n" for n,_ in units)+header+"".join(combine)
    final+=f"""theorem disk{i} : RowChecks.disk directions ({i} : Address) = true := by
  have h := {root}
  change (Fragments.disk (Index.entry {i}) (directions {i})).run = true at h
  rw [disk_eq] at h
  exact h
"""+footer+f"#print axioms {ns}.disk{i}\n"
    units.append((name,final))
    return units


def jobs(rows, selected, bins):
    """Balance the number and estimated complexity of open subtrees."""
    require(len(set(selected))==len(selected) and set(selected)<=OPEN,"invalid jobs")
    require(k.RESERVED.isdisjoint(selected),"overlapping address")
    costmap=SCHEDULE["weights"]
    groups=[[] for _ in range(bins)]
    work=[0]*bins
    for i in sorted(selected,key=lambda i:(-costmap[str(i)],i)):
        j=min(range(bins),key=lambda j:(work[j],j))
        groups[j].append(i)
        work[j]+=costmap[str(i)]
    require(sorted(sum(groups,[]))==sorted(selected),"disjoint partition")
    return [list(reversed(part)) for part in groups]
