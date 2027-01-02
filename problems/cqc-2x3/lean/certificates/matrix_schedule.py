"""Bound peak memory by separating the largest pivot reduction.

This schedule changes no Lean declaration. Each input is first produced
in its ordinary order. Every imported numerical object must have been
checked in an earlier group before a compiler can be started.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
import sys
import time

sys.path.insert(0,str(Path(__file__).resolve().parent))
from record_replay import require


def groups(i, count, stream):
    require(0<i<992 and count>0,i)
    root=f"ProofMatrix{i:04d}"
    src={}
    for stage,n,s in stream:
        require(stage==0 and n not in src and
                re.fullmatch(root+r"(?:Part\d+)?",n),n)
        src[n]=s
        if n==root:
            break
    require(root in src and len(src)==7*count+1,"packed proof size")
    done=set()
    def step(names):
        require(names and len(names)==len(set(names)) and len(names)<=3,names)
        for n in names:
            require(n in src and n not in done,n)
            imports=set(re.findall(r"^import CQC\.(\w+)$",src[n],re.M))
            require(imports and all(not key.startswith("Proof") or key in done for key in imports),
                    ("unsatisfied import",n))
        done.update(names)
        return [(n,src[n]) for n in names]
    batches=[]
    open_join=[]
    for j in range(count):
        prefix=f"{root}Part{j+1}00"
        guard=f"{root}Part{3*j}"
        batches.append(step(open_join+[guard,prefix+"10"]))
        batches.append(step([prefix+"11"]))
        batches.append(step([prefix+t for t in ("12","20","30")]))
        open_join=[prefix+"99"]
    batches.append(step(open_join))
    batches.append(step([root]))
    require(done==set(src),"omitted input")
    return batches


def run(i,count,stream,prove,limits,end):
    schedule=groups(i,count,stream)
    with ThreadPoolExecutor(max_workers=3) as pool:
        for batch in schedule:
            if time.monotonic()>end:
                print("DEFER",batch[0][0],flush=True)
                return False
            mem=limits()
            if len(batch)>1 and mem and mem[1]>=13000 and (os.cpu_count() or 1)>=3:
                print("INDEPENDENT",*[n for n,_ in batch],flush=True)
                work=[pool.submit(prove,n,s) for n,s in batch]
                results=[w.result() for w in work]
            else:
                results=[prove(n,s) for n,s in batch]
            if not all(results):
                return False
    print("All",len(schedule),"groups for matrix",i,"passed.",flush=True)
    return True
