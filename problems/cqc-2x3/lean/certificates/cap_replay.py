"""Regenerate the Lean source for the two fixed qutrit comparisons.

The ordinary numerical input is the paper's checks/cover tree. Every
mathematical assertion used downstream is an explicit Lean theorem.
The manifest is only for checking that regeneration is reproducible.
"""
from pathlib import Path
import argparse
import sys
import os
import subprocess
import hashlib
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
DATA = ROOT.parent / "checks" / "cover"


def require(test, msg):
    if not test:
        raise ValueError(msg)


def scripts(dest):
    out = dest / "CQC"
    out.mkdir(parents=True)
    sys.path.insert(0, str(DATA))
    sys.path.insert(0, str(ROOT / "gram"))
    import replay as gram_replay
    import groupgram
    import liftgram
    import ordinary
    import localize
    import caprows
    import assemble
    import grams
    gram_replay.check_inputs()
    for tag in ("H00", "H01"):
        data = grams.read_file(DATA/"endpoints"/(tag+".gz"))
        groupgram.generate(DATA/"endpoints"/(tag+".gz"), out)
        for b,(S,tri) in enumerate(data["forms"]):
            name=f"Gram{tag}Block{b}"
            K = liftgram.transform(liftgram.matrix(tri), S, 105 if b<4 else 90)
            liftgram.output(out, name, liftgram.transformed(name,S,K,liftgram.SCALE))
        for b in range(4):
            ordinary.make_main(grams, dest, tag, b)
        for b in range(3):
            localize.local(grams, dest, data, b)
        localize.verify(grams, dest, data)
        caprows.center(grams, dest, tag)
    parts = caprows.chunks(grams)
    caprows.formula(dest, parts)
    for tag, group in parts.items():
        caprows.collect_row(dest,tag,group)
    for tag in ("H00","H01"):
        assemble.compose(dest, tag)


def hash_source(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def check(dest, case):
    manifest = (HERE/(case+"-source.sha256")).read_text().splitlines()
    paths = [line.split() for line in manifest]
    count = {"cap":58, "square":197}[case]
    require(len(paths)==count and len(set(p for sha,p in paths))==count, "manifest count")
    src=dest/"CQC"
    require(sorted(p.name for p in src.glob("*.lean"))==sorted(p for sha,p in paths),
            "unexpected generated files")
    for sha,name in paths:
        require(hash_source(src/name)==sha, "generation mismatch in "+name)
    print(f"{case} reproduced {count} Lean modules in dependency order.",flush=True)
    return [p[:-5] for _,p in paths]


def validate_report(src, stdout):
    """Check declaration names in order as well as their axiom sets."""
    pattern=re.compile(r"^'([^']+)' (?:does not depend on any axioms|"
                       r"depends on axioms: \[propext(?:, Classical.choice)?(?:, Quot.sound)?\])$")
    content=src.read_text()
    require(not re.search(r'\b(sorry|admit|sorryAx|native_decide|unsafe|axiom|ofReduceBool|ofReduceNat|implemented_by|extern)\b',content),
            'unexpected proof escape in '+src.name)
    expected=re.findall(r'^#print axioms (\S+)$',content,re.M)
    actual=stdout.splitlines()
    require(len(actual)==len(expected), 'declaration count in '+src.name)
    for n,line in zip(expected,actual,strict=True):
        found=pattern.fullmatch(line)
        require(found and (found[1]==n or found[1].endswith('.'+n)),
                "unexpected declaration or dependencies for "+n+" in "+src.name)


def run(dest,order,conclusion):
    lib=dest/"lib"/"CQC"
    lib.mkdir(parents=True)
    original=ROOT/".lake/build/lib/lean/CQC"
    require(original.is_dir(), "use the pinned Lake project, see the build instructions")
    for p in original.rglob("*.olean"):
        if p.stem not in order and p.stem!=conclusion:
            f=lib/p.relative_to(original)
            f.parent.mkdir(exist_ok=True, parents=True)
            f.symlink_to(p)
    env=os.environ.copy()
    env['LEAN_PATH']=str(lib.parent)+os.pathsep+env.get('LEAN_PATH','')
    with (dest/'reports.txt').open("x") as report:
        modules=order+[conclusion] if conclusion else order
        for name in modules:
            branch = HERE if name==conclusion else dest
            print("Checking",name,flush=True)
            result=subprocess.run(["lean","-s131072","-DwarningAsError=true",f"--root={branch}",
                  "-o",str(lib/(name+".olean")),str(branch/'CQC'/(name+'.lean'))],
                  cwd=ROOT,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            (dest/(name+".log")).write_text(result.stdout)
            require(result.returncode==0,f"compilation failed in {name}")
            validate_report(branch/'CQC'/(name+'.lean'),result.stdout)
            report.write(result.stdout)
            report.flush()
    print(f"Verified {len(modules)} Lean modules through {modules[-1]}.",flush=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('directory',type=Path,help='new empty output location')
    p.add_argument('--generate-only',action='store_true')
    args=p.parse_args()
    dest=args.directory.resolve()
    dest.mkdir(parents=True, exist_ok=False)
    scripts(dest)
    modules=check(dest,"cap")
    if not args.generate_only:
        run(dest,modules,"CapProved")


if __name__=='__main__':
    main()
