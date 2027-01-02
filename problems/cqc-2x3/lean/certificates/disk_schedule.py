"""Parallelize fresh disk checks only along independent branches.

The same Lean files are compiled with the same kernel and checked by
the same reporting function. Reading the input and finishing the disk
each get a dedicated process. Only intermediate files are interleaved.
"""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from collections import defaultdict
from pathlib import Path
import re
import os
import heapq
import sys
import time

sys.path.insert(0,str(Path(__file__).resolve().parent))
from record_replay import require


def plan(i,items):
    """Validate the graph in the original generation order."""
    root=f"ProofDisk{i:04d}"
    sources={}
    edges={}
    children=defaultdict(list)
    numbering={}
    helpers={"ParsedDisk","ReadChunks","Visit","LaneMotion","LaneCost","GainCheckpoint"}
    for name,body in items:
        require(re.fullmatch(root+r"(?:Part\d+)?",name) and name not in sources,name)
        deps=set(re.findall(r"^import CQC\.(\w+)$",body,re.M))
        require(deps and all(m in helpers or m in sources for m in deps),("dependency",name))
        require("#print axioms " in body and body.endswith("\n"),name)
        edges[name]=deps-helpers
        for m in edges[name]:
            children[m].append(name)
        numbering[name]=len(sources)
        sources[name]=body
    require(sources and next(reversed(sources))==root,"disk root")
    height={}
    for name in reversed(sources):
        require(name==root or children[name],("unused module",name))
        height[name]=1+max((height[m] for m in children[name]),default=0)
    return sources,edges,children,{n:(-height[n],numbering[n]) for n in sources}


def run(i,items,prove,width,limits,end):
    """Give imports time to finish. Stop after a rejection or the time limit."""
    require(type(width) is int and 1<=width<=4,"workers")
    nodes,edges,children,priority=plan(i,items)
    def exclusive(n):
        return "Part" not in n or re.fullmatch(r"ProofDisk\d{4}Part4\d{4}",n) is not None

    todo=[(priority[n],n) for n in nodes if not edges[n]]
    heapq.heapify(todo)
    width=min(width,os.cpu_count() or 1)
    print("WORKERS",width,"available MiB",limits(),flush=True)
    completed=set()
    active={}
    errors=[]
    high=0
    with ThreadPoolExecutor(max_workers=width) as pool:
        while todo or active:
            if time.monotonic()>end:
                print("DEFER",i,"after",len(completed),"of",len(nodes),flush=True)
                return False
            while todo and len(active)<width and not errors:
                n=todo[0][1]
                if active:
                    available=limits()
                    if not available or available[1]<(7600 if len(active)>=3 else 6500) or exclusive(n) or any(
                            exclusive(m) for m in active.values()):
                        break
                heapq.heappop(todo)
                require(n not in completed and not edges[n] and n not in active.values(),n)
                active[pool.submit(prove,n,nodes[n])]=n
                high=max(high,len(active))
            if not active:
                break
            done,_=wait(list(active),return_when=FIRST_COMPLETED)
            for result in done:
                name=active.pop(result)
                if not result.result():
                    errors.append(name)
                    continue
                require(name not in completed,name)
                completed.add(name)
                for child in children[name]:
                    edges[child].remove(name)
                    if not edges[child]:
                        heapq.heappush(todo,(priority[child],child))
    print("DEPENDENCIES",i,len(completed),"of",len(nodes),"peak",high,"rejected",errors,flush=True)
    if errors:
        return False
    require(completed==set(nodes),"unreached disk modules")
    return True
