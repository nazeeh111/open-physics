"""Compile the physical implication for U01 in the same Lean distribution as the rows.

The existing 601-module library supplies the common imports. Regenerate and
compare all 209 fixed-catalogue sources before using them. Each compiler
process receives a bounded job. The manifest makes an interrupted build
resumable, but is never imported as a mathematical argument.
"""
import argparse
import json
import os
from pathlib import Path
import re
import sys
import subprocess
import time

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import fixed_catalog as catalogue
import kernel_batch as k
from kernel_library import digest,verify
from record_replay import require
from cap_replay import validate_report

ROOT=HERE.parent
FINAL="SectorApplication"
ENTRY="CQC.Cover.Support.from_first_sector"
MAX_SECONDS=300*60


def order(folder, base):
    fixed=catalogue.check(folder,catalogue.NAMES)
    sources={n:folder/"CQC"/(n+".lean") for n in fixed}
    todo=[]
    active=set()

    def visit(n):
        if n in todo or (base/"CQC"/(n+".olean")).is_file():
            return
        require(n not in active,n)
        active.add(n)
        if n not in sources:
            paths=[p/"CQC"/(n+".lean") for p in (ROOT,HERE)]
            files=[p for p in paths if p.is_file()]
            require(len(files)==1, ("source",n))
            sources[n]=files[0]
        f=sources[n]
        with f.open() as stream:
            for line in stream:
                if not line.strip():
                    continue
                if not line.startswith("import "):
                    break
                mod=line.split()[1]
                if mod.startswith("CQC."):
                    visit(mod[4:])
        active.remove(n)
        todo.append(n)
    # The large cases appear early, so a memory limit is visible promptly.
    for n in ["RectGramB44", "RectScreenB44", *fixed, FINAL]:
        visit(n)
    require(len(todo)==len(set(todo)) and set(fixed)<=set(todo), "fixed closure")
    require(todo[-1]==FINAL and "RectProved" in todo, "application")
    return [(n,sources[n]) for n in todo]


def plan(folder, base):
    tasks=order(folder,base)
    require(len(tasks)==226,"unexpected import closure")
    print("Plan",len(tasks),"including",len(catalogue.NAMES),"comparisons.",flush=True)
    print("Additional imports",[n for n,p in tasks if p.parent!=folder/"CQC"],flush=True)
    return tasks


def make(base,folder,work,saved,prior=None):
    start=time.monotonic()
    cfg=json.loads((HERE/"batches/cuts.json").read_bytes())
    verify(base,cfg["revision"],cfg["digest"])
    require("version 4.19.0," in subprocess.check_output(["lean","--version"],text=True),"compiler")
    env=dict(os.environ,LEAN_NUM_THREADS="1",LEAN_PATH=os.pathsep.join([str(work),str(base)]))
    folder.mkdir()
    print("Regenerating the comparison catalogue",flush=True)
    catalogue.generate(folder,catalogue.NAMES)
    tasks=plan(folder,base)
    (work/"CQC").mkdir(parents=True)
    for obj in (base/"CQC").glob("*.olean"):
        (work/"CQC"/obj.name).symlink_to(obj)
    index={}
    if prior:
        require(digest(saved/"manifest.json")==prior,"previous manifest")
        index=json.loads((saved/"manifest.json").read_bytes())
        require(set(index)=={n for n,p in tasks[:len(index)]},"unexpected prefix")
    else:
        (saved/"CQC").mkdir(parents=True)
    for n,f in tasks:
        obj=saved/"CQC"/(n+".olean")
        log=saved/"CQC"/(n+".txt")
        src=work/"CQC"/(n+".lean")
        os.link(f,src) if f.is_relative_to(folder) else src.write_bytes(f.read_bytes())
        for line in re.findall(r"^import CQC\.(\w+)",src.read_text(),re.M):
            require((work/"CQC"/(line+".olean")).is_file(),("missing import",line))
        if n in index:
            require([digest(p) for p in (src,obj,log)]==index[n],("changed",n))
            validate_report(src,k.normalized(log.read_text()))
        else:
            if time.monotonic()-start>MAX_SECONDS:
                raise RuntimeError("continuation required before "+n)
            print("CHECK",len(index)+1,n,flush=True)
            cmd=["lean","-j1","-s131072","-DwarningAsError=true",
                 "--root="+str(work),"-o",str(obj),str(src)]
            with log.open("xb") as out:
                code=k.compile_module(cmd,env,out,2000,n)
            report=k.normalized(log.read_text())
            if code or not obj.is_file():
                print(report[:2000],flush=True)
                raise RuntimeError(n)
            try:
                validate_report(src,report)
            except ValueError:
                print(report[:1500],flush=True)
                raise
            index[n]=[digest(p) for p in (src,obj,log)]
            require(index[n][0]==digest(f),n)
            (saved/"next.json").write_text(json.dumps(index,sort_keys=True,indent=1)+"\n")
            (saved/"next.json").replace(saved/"manifest.json")
            print("PASS",n,round(time.monotonic()-start,1),flush=True)
        (work/"CQC"/obj.name).symlink_to(obj)
    print((saved/"CQC"/(FINAL+".txt")).read_text(),flush=True)
    print("Applications and all fixed comparisons checked",len(index),digest(saved/"manifest.json"))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path)
    p.add_argument("--prior")
    args=p.parse_args()
    d=args.directory.resolve()
    try:
        make(d/"library",d/"comparisons",d/"compile-physics",d/"physics",args.prior)
    finally:
        manifest=d/"physics"/"manifest.json"
        if manifest.is_file():
            print("CHECKPOINT",len(json.loads(manifest.read_bytes())),digest(manifest),flush=True)
