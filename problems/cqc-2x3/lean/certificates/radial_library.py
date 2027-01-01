"""Build a verified collection of imports for subsequent Linux joins.

Only Lean objects from the already pinned project are included in the
temporary build cache. A source-only route is provided independently.
"""
from pathlib import Path
import argparse
import json
import os
import re
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import kernel_library as library
import sector_project as sector
import sector_replay as common
from kernel_library import digest
from record_replay import require

BRIDGE=["RadialCore","RadialPhysical","RadialBands","RadialExisting"]


def audit(work,lib,names):
    """Replay the new theorem modules into a kernel environment without them."""
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(work),str(lib)]),LEAN_NUM_THREADS="1")
    cmd=["lean","-j1","-s131072","--run",str(HERE/"RecheckModules.lean"),
         *("CQC."+n for n in names)]
    result=subprocess.run(cmd,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(result.stdout,flush=True)
    require(result.returncode==0 and
            re.search(r"Passed "+str(len(names))+r" modules with [1-9]\d* replayed, 0 repeated and 0 excluded declarations\.",
                      result.stdout),"kernel replay")


def save(temp, work, lib):
    dest=temp/"radial"
    (dest/"CQC").mkdir(parents=True)
    cache={}
    for f in sorted((work/"CQC").glob("*.olean")):
        if (lib/"CQC"/f.name).is_file():
            require(f.resolve()==(lib/"CQC"/f.name).resolve(), f)
            continue
        require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*",f.stem), f.name)
        target=dest/"CQC"/f.name
        shutil.copyfile(f,target)
        cache[f.stem]=digest(target)
        require(cache[f.stem]==digest(f),f.stem)
    for n in [*BRIDGE,"RestoredRows","JoinedPurity","RectProved","SmallProved","StripGeometry"]:
        require(n in cache,n)
    source={}
    for f in (work/"CQC").glob("*.lean"):
        source[f.stem]=digest(f)
    require(set(source)<=set(cache),"source coverage")
    index=dest/"manifest.json"
    state=dict(objects=cache, sources=source, library=digest(lib/"imports.json"))
    index.write_text(json.dumps(state,sort_keys=True,indent=1)+"\n")
    print("RADIAL_LIBRARY",digest(index),len(cache),len(source),flush=True)


def install(temp, pin):
    lib=temp/"library"
    cfg=json.loads((HERE/"batches/cuts.json").read_bytes())
    library.verify(lib,cfg["revision"],cfg["digest"])
    folder=temp/"radial"
    index=folder/"manifest.json"
    require(digest(index)==pin,"radial import manifest")
    state=json.loads(index.read_bytes())
    require(state["library"]==cfg["digest"],"underlying library")
    pkg=temp/"integration"/"CQC"
    pkg.mkdir(parents=True)
    for f in (lib/"CQC").glob("*.olean"):
        (pkg/f.name).symlink_to(f)
    modules=state["objects"]
    for n,h in modules.items():
        require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*",n),n)
        obj=folder/"CQC"/(n+".olean")
        require(obj.is_file() and not obj.is_symlink() and digest(obj)==h,n)
        (pkg/obj.name).symlink_to(obj)
    for n in [*BRIDGE,"StripGeometry","ReachGeometry","ReachLocation","LightPurity",
              "ReachPhysical","JoinedPurity"]:
        require(n in modules and digest(HERE/"CQC"/(n+".lean"))==state["sources"][n],n)
    print("Verified",len(modules),"archived objects against",pin,flush=True)


def build(temp, physics):
    work,lib=temp/"integration",temp/"library"
    sector.restore(temp,physics,additional=BRIDGE)
    audit(work,lib,BRIDGE)
    save(temp,work,lib)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("folder",type=Path)
    p.add_argument("physics")
    p.add_argument("--geometry-only",action="store_true")
    a=p.parse_args()
    temp=a.folder.resolve()
    if a.geometry_only:
        common.build("RadialControl",(HERE/"CQC/RadialControl.lean").read_text(),
                     temp/"integration",temp/"library")
        audit(temp/"integration",temp/"library",["RadialControl"])
    else:
        build(temp,a.physics)
