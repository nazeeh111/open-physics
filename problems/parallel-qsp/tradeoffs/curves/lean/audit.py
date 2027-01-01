"""Replay the formal supplement using an already installed Lean 4.19.0.
No nonstandard Python dependencies. Run under 'lake env' as in README.md.
"""
from collections import Counter
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

from contextlib import contextmanager
import shutil
import sys

@contextmanager
def scratch(prefix):
    """Remove work files and report any directory left by the local filesystem."""
    path = Path(tempfile.mkdtemp(prefix=prefix))
    try:
        yield path
    finally:
        shutil.rmtree(path,ignore_errors=True)
        if path.exists():
            if any(not item.is_dir() for item in path.rglob("*")):
                raise OSError(f"Cannot remove temporary work files in {path}")
            print("Only empty work directories remain at",path,file=sys.stderr)



HERE = Path(__file__).resolve().parent
SOURCES = ("RobustLevels","DistanceProducts","SharpPair","AxiomChecks")
SAFE = {"Classical.choice","Quot.sound","propext"}
IDENT = re.compile(r"^(?:theorem|def|abbrev|structure|local instance) ([A-Za-z0-9_]+)",re.M)
RESULT = re.compile(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)")
CONTROL = """import SharpPair
example : (⨆ u, Lift.Pair.pair.cost u) = (73:ℝ) :=
  Lift.Pair.exact_sup
"""

def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def declarations(source):
    check(not re.search(r"\b(?:sorry|admit|axiom|opaque|unsafe|partial)\b",source),
          "unexpected declaration or placeholder")
    names=[]
    path=[]
    for line in source.splitlines():
        if line.startswith("namespace "):
            path.append(line.split()[1])
        elif line.startswith("end ") and path and line.split()[1]==path[-1]:
            path.pop()
        else:
            m=IDENT.match(line)
            if m: names.append(".".join(path+[m.group(1)]))
    check(not path,"unterminated namespace")
    return names


def inspect(main,roots,tests,audit,report):
    names=declarations(main)+declarations(roots)+declarations(tests)
    reviewed = re.findall(r"^#print axioms (\S+)",audit,re.M)
    check(len(set(names))==len(names) and len(names)==77,"declaration inventory")
    check(Counter(names)==Counter(reviewed),"missing or repeated axiom request")
    outputs=RESULT.findall(report)
    check(Counter(n for n,_ in outputs)==Counter(names),"incomplete axiom transcript")
    allowed=set()
    for name,raw in outputs:
        deps={v.strip() for v in raw.split(",") if v.strip()}
        check(deps<=SAFE, f"unexpected axioms for {name} {deps-SAFE}")
        allowed.update(deps)
    print("Axiom reports",len(names),"observed",", ".join(sorted(allowed)))


def compile_module(cwd,env,name,reject=False):
    argv=["lean","-j","1","-DwarningAsError=true"]
    if not reject:
        argv.extend(["-o",name+".olean"])
    argv.append(name+".lean")
    p=subprocess.run(argv,cwd=cwd,env=env,text=True,encoding="utf-8",
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if reject:
        check(p.returncode!=0 and "type mismatch" in p.stdout and "73" in p.stdout
              and "exact_sup" in p.stdout, "wrong-value control did not fail as expected\n"+p.stdout)
        print("False supremum 73 rejected")
    else:
        check(p.returncode==0 and "warning:" not in p.stdout.lower(),p.stdout)
        print(name,"verified",flush=True)
    return p.stdout


def main():
    version=subprocess.check_output(["lean","--version"],text=True)
    check("version 4.19.0," in version,version)
    print(version.strip(),flush=True)
    sources=[]
    with scratch("lift-levels-") as temp:
        cwd=Path(temp)
        env=os.environ.copy()
        paths=[os.path.abspath(p) for p in env.get("LEAN_PATH","").split(os.pathsep) if p]
        env["LEAN_PATH"]=os.pathsep.join([str(temp)]+paths)
        for name in SOURCES:
            raw=(HERE/(name+".lean")).read_bytes()
            print(hashlib.sha256(raw).hexdigest(),name+".lean",flush=True)
            (cwd/(name+".lean")).write_bytes(raw)
            sources.append(raw.decode("utf-8"))
            report=compile_module(cwd,env,name)
        print(report,end="",flush=True)
        inspect(*sources,report)
        (cwd/"Rejected.lean").write_text(CONTROL,encoding="utf-8")
        compile_module(cwd,env,"Rejected",reject=True)
    print("Formal replay complete")


if __name__=="__main__":
    main()
