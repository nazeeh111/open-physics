"""Check the order against independently parsed imports, including failure cases."""
from pathlib import Path
import re
import threading
import time
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from record_replay import require
import disk_schedule as scheduler
import mixed_disk as mix
import typed_frontier as typed


def toy():
    root="ProofDisk0001"
    def n(j):
        return root+("Part"+str(j) if j else "")
    def body(*ns):
        return "".join("import CQC."+s+"\n" for s in ns)+"#print axioms A\n"
    items=[(n(40000),body("ParsedDisk"))]+[
        (n(j),body(n(40000))) for j in [1,2,3]]+[(n(0),body(n(1),n(2),n(3)))]
    for bad in [items[:-1],items+[items[-1]],list(reversed(items)),items[1:],
                items[:-1]+[(n(0),body(n(0)))],items[:-1]+[(n(0),body(n(1)))]]:
        try:
            scheduler.plan(1,bad)
        except (ValueError,RuntimeError):
            continue
        raise ValueError("undetected invalid graph")
    for width in [1,2,3]:
        check(1,items,width)
    seen=[]
    def fail(name,body):
        seen.append(name)
        return name!=n(2)
    require(not scheduler.run(1,items,fail,3,lambda:(16000,15000),time.monotonic()+30),"ignored rejection")
    require(root not in seen and len(set(seen))==len(seen),"used failed branch")
    require(not scheduler.run(1,items,fail,2,lambda:None,0),"missed time limit")
    print("Invalid dependencies, bad endpoints and rejection checks passed.")


def check(i,items,width):
    sources=dict(items)
    done=set()
    lock=threading.Lock()
    def run(name,body):
        parents={x for x in re.findall(r"^import CQC\.(\w+)$",body,re.M) if x.startswith('Proof')}
        with lock:
            require(sources[name]==body and parents<=done and name not in done,("early",name))
        time.sleep(0.0005)
        with lock:
            require(name not in done,"duplicate run")
            done.add(name)
        return True
    require(scheduler.run(i,items,run,width,lambda:(16000,15000),time.monotonic()+120),"incomplete")
    require(done==set(sources) and len(done)==len(items),"lost module")


def real():
    from matrix_archive import load
    records={k:r for g in load().values() for k,r in g["entries"].items() if k.startswith("rB")}
    data=typed.decoded()
    for i in [560,587,669]:
        t,ds=data[i]
        label="r"+t
        entry=(label,records[label],ds[1][1],ds[0][1])
        sequence=list(mix.generate(i,entry))
        check(i,sequence,3)
        print("Order verified for every import at",i,"without recomputing a numerical result.")


if __name__=="__main__":
    toy()
    if sys.argv[1:]==["--real"]:
        real()
