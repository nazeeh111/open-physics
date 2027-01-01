"""Split the horizontal tree of a constant-order contact after checking its costs.

All numerical proofs below refer to the original frame. In particular the
probe at a moving contact uses the full order in the recorded ticket.
"""
import json
import re
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import disk_frontier
import kernel_batch as k
import series_contact
from record_replay import require


def cost(row):
    data=row[4:] if row[2]=="P" else row[2:]
    if data[0]=="M":
        return 4*(int(data[2])+int(data[3]))
    if data[0] in ("N","G"):
        return 4*int(data[2])
    if data[0]=="F":
        return 7+int(data[5])
    return 8


def split(i,entry,original):
    label,plan,text,other=entry
    require(other is None and label.startswith("rT") and i!=1190,i)
    require(all(l=="u" or l.startswith("p ") for l in text.splitlines()),i)
    base=f"ProofDisk{i:04d}Part"
    header=original[0][0]
    require(header==base+"50000" and original[-2][0]==base+"99999",i)
    ns=series_contact.NS+f".Cost{i}"
    root=f"(Sweep.Contact.inspect {label} archive (pack proposed))"
    cells={p[2:]:v for p,v in disk_frontier.tickets(entry).items() if p.startswith("10")}
    require(len(cells)==k.cells(text) and len({int(t[1]) for t in cells.values()})==1,i)
    pending=[]
    parents=[]
    def walk(bits,desc):
        require(desc,(i,bits))
        name="at_"+(bits or "top")
        weight=sum(cost(cells[p]) for p in desc)
        if len(desc)==1 or weight<=42:
            pending.append((weight,bits,name))
            return name
        require(bits not in cells,bits)
        l,r=(walk(bits+d,[p for p in desc if p.startswith(bits+d)]) for d in "01")
        parents.append(f"private theorem {name} : {root}.checked {k.path(bits)} :=\n"
                       f"  Fragments.Test.join {root} {k.path(bits)} {l} {r}\n")
        return name

    last=walk("",list(cells))
    require(len(pending)==len(parents)+1,i)
    require(all(sum(p.startswith(b) for _,b,_ in pending)==1 for p in cells),i)
    yield from original[:-2]
    imports=[]
    for j,(_,bits,name) in enumerate(sorted(pending)):
        part=base+str(60000+j)
        imports.append(part)
        body=f"theorem {name} : {root}.checked {k.path(bits)} := by\n  unfold Fragments.Test.checked\n  decide +kernel"
        yield part,series_contact.module(ns,[header,"ProbeSplit"],body,[name])
    result="\n".join(parents)+f"""
theorem result : probes proposed = true :=
  Sweep.Contact.of_checked {last}"""
    yield original[-2][0],series_contact.module(ns,imports,result,["result"])
    yield original[-1]


def resume(out,selected):
    ledger=json.loads((HERE/"batches/contact-inputs.json").read_bytes())
    restored={}
    for i in selected:
        if str(i) not in ledger:
            continue
        previous=ledger[str(i)]
        key=previous["cache"]
        require(re.fullmatch(r"cqc-results-\d+-\d+-1",key),key)
        src=out.parent/"cached"/key
        require(k.kernel_library.digest(src/"receipts.json")==previous["manifest"],key)
        for name,h,v in previous["entries"]:
            require(re.fullmatch(f"ProofDisk{i:04d}Part5000[012]",name),name)
            f,o,t=[src/"CQC"/(name+s) for s in (".lean",".olean",".txt")]
            require(all(p.is_file() and not p.is_symlink() for p in (f,o,t)),name)
            require(k.kernel_library.digest(f)==h and k.kernel_library.digest(o)==v,name)
            k.cap_replay.validate_report(f,t.read_text())
            require(name not in restored,name)
            (out/"CQC"/o.name).symlink_to(o)
            restored[name]=dict(artifact=v,source=f.read_text())
    return restored
