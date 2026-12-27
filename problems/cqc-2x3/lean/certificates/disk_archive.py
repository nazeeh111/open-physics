"""Rebuild the original data, then check the supplied disk subdivisions.

The integer and Lean execution modes are numerical tests. They do not add
theorems to a Lean environment. Kernel-checked instances are listed separately.
All output goes to a new directory. Use a C++17 compiler with __int128.
"""
from pathlib import Path
import argparse
import gzip
import json
import os
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0,str(HERE))

import cap_replay
import disk_cells
import disk_input
import record_replay

require = cap_replay.require
# File, SHA-256 after decompression, records, leaves, sharper orders.
PACKS = {
    "B": ("disk-bounded.json.gz",
          "c546f3098459663d8cade470370e787afdb751dd4f6e72cd1269ab012c84e5cb",
          992,470309,340),
    "T": ("disk-tail.json.gz",
          "6848fde0e9f272a577d7692ed0996bfa165301df7a9c5c31cdab5e4d4236e21b",
          280,18337,275),
    "U": ("disk-free.json.gz",
          "517262a5c20ededf87ac2efc5afa003bff0289333e786dfc1179fd70cad1d02b",
          481,28052,0),
}
STREAM = "b55b3514bd2f14201fab284267d64f5433dd63a2bda41f5187dad3c013124f56"


def check_directions(labels, keys):
    """Exactly one reverse tree and, off the tail, exactly one forward tree."""
    needed = {(tag, b) for tag in labels for b in ((1,) if tag.startswith("T") else (0, 1))}
    for tag, b in keys:
        require(type(b) is int and (tag, b) in needed, "unknown or duplicate direction")
        needed.remove((tag, b))
    require(not needed, "missing direction")


def direction_controls():
    labels = {"B01_0001", "T01_0001", "U01_0001"}
    good = [("B01_0001", 0), ("B01_0001", 1), ("T01_0001", 1),
            ("U01_0001", 0), ("U01_0001", 1)]
    check_directions(labels, reversed(good))
    invalid = [good[:j] + good[j+1:] for j in range(len(good))]
    invalid += [good + [good[0]], good + [("T01_0001", 0)],
                [("B01_0001", False)] + good[1:], good[:-1] + [("U01_0001", 2)]]
    for keys in invalid:
        try:
            check_directions(labels, keys)
        except ValueError:
            continue
        raise ValueError("accepted damaged direction list")


def prepare(dest,family):
    dest.mkdir(parents=True,exist_ok=False)
    order = record_replay.generate(dest)
    archive = dict(disk_input.cases(dest/"CQC",ROOT))
    require(len(archive) == 1753, "record count")
    name,digest,total,expected_leaves,tight = PACKS[family]
    labels = {t for t in archive if t.startswith(family)}
    require(len(labels) == total, "family count")
    data = dest/"coefficients.txt"
    data.write_text("".join(k+"\n"+v for k,v in archive.items()))
    require(cap_replay.hash_source(data) == STREAM, "coefficient stream")

    disk_cells.controls()
    direction_controls()
    raw = gzip.decompress((HERE/name).read_bytes())
    file = dest/"proposals.json"
    file.write_bytes(raw)
    require(cap_replay.hash_source(file) == digest, "changed archive")
    rows = json.loads(raw)
    check_directions(labels, ((tag,b) for tag,b,_,_ in rows))
    terms = {}
    for tag,b,mode,source in rows:
        require(mode in ("plain","tight"), "invalid table selection")
        tree = disk_cells.load(source)
        require("\n".join(tree.lines())+"\n" == source, "noncanonical tree")
        path = dest/mode/f"{tag}-{b}.tree"
        path.parent.mkdir(exist_ok=True)
        with path.open("x") as f:
            f.write(source)
        leaves = sum(line.startswith("p ") for line in source.splitlines())
        require(len(source.splitlines()) == 2*leaves-1, "incomplete tree")
        terms[tag,b] = (mode,path,leaves)
    require(sum(v[2] for v in terms.values()) == expected_leaves, "leaf count")
    require(sum(v[0] == "tight" for v in terms.values()) == tight, "precision modes")
    print("Matched",total,"records,",len(terms),"directions and",expected_leaves,"leaves.",flush=True)
    modules = [n for n in order if n.startswith("Record"+family)]
    require(set(modules) == {"Record"+k[:3] for k in labels}, "record modules")
    return modules,terms


def integer(dest,tags,terms):
    src = HERE/"readback"/"readback.cpp"
    program = dest/"readback"
    cmd = shlex.split(os.environ.get("CXX","c++"))
    subprocess.run([*cmd,"-std=c++17","-O3","-ftrapv","-Wall","-Wextra","-Werror",
                    str(src),"-o",str(program)],check=True)

    def run(name,lines,success):
        (dest/(name+".jobs")).write_text("\n".join(lines)+"\n")
        out = dest/(name+".out")
        with out.open("x") as stream:
            p = subprocess.run([str(program),"coefficients.txt",name+".jobs"],cwd=dest,stdout=stream)
        require(p.returncode == (0 if success else 1), "unexpected status, inspect "+str(out))
        rows = [x.split() for x in out.read_text().splitlines()]
        require(len(rows) == len(lines), "incomplete integer result")
        for job,row in zip(lines,rows,strict=True):
            require(row[:2] == job.split()[:2] and row[2] == ("OK" if success else "NO"), row)
        return rows

    key = min(tag for tag,_ in terms)
    mode,p,_ = terms[key,1]
    data = p.read_text()
    corrupt = ["p 1 E\n","u\np 1 E\n",data+"p 1 A\n",data.replace("p ","p 0 ",1)]
    commands = []
    for i,s in enumerate(corrupt):
        b = "bad"+str(i)+".tree"
        (dest/b).write_text(s)
        commands.append(f"{key} 1 {int(mode == 'tight')} {b}")
    run("controls",commands,False)
    jobs = [f"{a} {b} {int(terms[a,b][0] == 'tight')} {terms[a,b][1].relative_to(dest)}"
            for a,b in tags]
    rows = run("selected",jobs,True)
    for tag,row in zip(tags,rows,strict=True):
        require(int(row[3]) == terms[tag][2], "wrong leaf count "+str(tag))
    print("Integer checks passed on",len(rows),"directions and",sum(int(x[3]) for x in rows),"leaves.")


def evaluate(dest,order,tags,terms,family):
    cap_replay.run(dest,order,None)
    env = os.environ.copy()
    env["LEAN_PATH"] = str(dest/"lib")+os.pathsep+env.get("LEAN_PATH","")
    with (dest/"evaluation.txt").open("x") as report:
        for start in range(0,len(tags),40):
            part = tags[start:start+40]
            cmd = ["lean","-j1","-s131072","-DwarningAsError=true","--run",
                   str(HERE/("Check"+family+".lean")),*(str(terms[t][1]) for t in part)]
            with subprocess.Popen(cmd,cwd=ROOT,env=env,stdout=subprocess.PIPE,text=True) as p:
                for label in part:
                    s = p.stdout.readline()
                    require(s.split()==[terms[label][1].stem,terms[label][0],"accepted"],s)
                    print(s,end="",flush=True)
                    report.write(s)
                    report.flush()
                require(p.stdout.read()=="" and p.wait()==0,"unfinished Lean evaluation")
    print("Lean disk evaluations completed for",len(tags),"direction" if len(tags)==1 else "directions")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path,help="new output directory")
    p.add_argument("--family",choices=sorted(PACKS),default="T",help="B for bounded, T for tail, U for unrestricted")
    p.add_argument("--only",nargs="+",metavar="TAG",help="e.g. T01_0001 T03_0001")
    p.add_argument("--mode",choices=("generate","integer","lean"),default="integer")
    args = p.parse_args()
    dest = args.directory.resolve()
    order,terms = prepare(dest,args.family)
    labels = {k for k,_ in terms}
    selection = args.only or sorted(labels)
    require(len(selection)==len(set(selection)) and set(selection)<=labels,"invalid or duplicated record")
    tags = [(k,b) for k in selection for b in (0,1) if (k,b) in terms]
    if args.mode=="integer":
        integer(dest,tags,terms)
    elif args.mode=="lean":
        evaluate(dest,order,tags,terms,args.family)


if __name__ == "__main__":
    main()
