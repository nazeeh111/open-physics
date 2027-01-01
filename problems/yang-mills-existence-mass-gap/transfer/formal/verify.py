"""Run inside the pinned Lake environment. No downloads or writes to dependencies.

Usage: lake env python3 -IB verify.py
A fresh module directory is placed on LEAN_PATH before the dependency cache.
Any previous project build directory is removed from the search path.
"""
from __future__ import annotations
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HOME = Path(__file__).resolve().parent
os.chdir(HOME)
modules = ["Transfer", "Ratios", "Variance", "Thermal", "Score", "Wall", "Filter", "Count", "Sectors", "Prediction", "Advance", "Bridge", "Band", "Window", "Acceptance", "WindowAcceptance", "Angle", "Layers", "OrderedAcceptance", "Repair", "Pinning", "Refinement", "OneLevel", "Boxes", "Planes", "Crossed", "Records", "Exchange"]
axioms = {"propext", "Classical.choice", "Quot.sound"}
required = {
    "YangMills.Records.overlaps",
    "YangMills.Records.rectangle",
    "YangMills.Records.expand",
    "YangMills.Records.sorted",
    "YangMills.Records.contract",
    "YangMills.Records.weights",
    "YangMills.Records.interpolate",
    "YangMills.Records.Binary.trace",
    "YangMills.Records.Binary.cov",
    "YangMills.Records.Binary.perturb",
    "YangMills.Records.Binary.detect",
    "YangMills.Exchange.half",
    "YangMills.Exchange.overlap",
    "YangMills.Exchange.affinity",
    "YangMills.Exchange.localized",
    "YangMills.Crossed.Step.twice",
    "YangMills.Crossed.Step.eliminate",
    "YangMills.Crossed.Step.six",
    "YangMills.Crossed.Step.pair",
    "YangMills.Crossed.oriented",
    "YangMills.Crossed.angular",
    "YangMills.Crossed.rays",
    "YangMills.Crossed.threshold",
    "YangMills.Planes.move",
    "YangMills.Planes.cut",
    "YangMills.Planes.expand",
    "YangMills.Planes.openFaces",
    "YangMills.Planes.plane",
    "YangMills.Boxes.unchanged",
    "YangMills.Boxes.Pair.symm",
    "YangMills.Boxes.Pair.transpose",
    "YangMills.Boxes.Pair.fifth",
    "YangMills.Boxes.Pair.difference",
    "YangMills.Boxes.Pair.optimal",
    "YangMills.Refinement.sum_first",
    "YangMills.Refinement.telescope",
    "YangMills.Refinement.positive",
    "YangMills.Refinement.corner",
    "YangMills.Refinement.power",
    "YangMills.Refinement.slide",
    "YangMills.Refinement.subgrid",
    "YangMills.Refinement.paid",
    "YangMills.Refinement.promote",
    "YangMills.Refinement.matched",
    "Challenge.one_level",
    "YangMills.Repair.trial",
    "YangMills.Repair.tilt",
    "YangMills.Repair.compare",
    "YangMills.Repair.step",
    "YangMills.Repair.outward",
    "YangMills.Repair.quartic",
    "YangMills.Repair.event",
    "YangMills.Pinning.balanced",
    "YangMills.Pinning.price",
    "YangMills.Pinning.local_event",
    "YangMills.Pinning.exchange",
    "YangMills.Pinning.two_cells",
    "YangMills.Angle.square",
    "YangMills.Angle.gram",
    "YangMills.Angle.projections",
    "YangMills.Angle.excess",
    "YangMills.Angle.reserve",
    "YangMills.Angle.Cell.bounds",
    "YangMills.Angle.Strip.identity",
    "YangMills.Angle.Strip.major",
    "YangMills.Angle.Strip.ordered",
    "YangMills.Angle.Strip.regression",
    "YangMills.Angle.Paid.bound",
    "YangMills.Angle.pass",
    "YangMills.Angle.terminal",
    "YangMills.Angle.windows",
    "Challenge.ordered_strips",
    "Challenge.growing_windows", "YangMills.Window.span_sign", "YangMills.Window.divided",
    "YangMills.Window.absweights", "YangMills.Window.second_shape", "YangMills.Window.logconvex",
    "YangMills.Window.iterated", "YangMills.Window.finite", "YangMills.Window.endcost",
    "YangMills.Window.grow", "YangMills.Window.second", "YangMills.Window.first",
    "YangMills.Band.physical", "YangMills.Band.fluctuation", "YangMills.Band.enhancement",
    "YangMills.Band.dispersion", "YangMills.Band.trial", "YangMills.Band.doublet",
    "Challenge.from_experiments", "YangMills.Advance.Experiment.bound",
    "YangMills.Advance.samples", "YangMills.Advance.regression",
    "YangMills.Advance.raw", "YangMills.Advance.information",
    "YangMills.Prediction.entropy", "YangMills.Prediction.translate",
    "YangMills.Prediction.marginal", "YangMills.Prediction.shifted",
    "Challenge.all_phases", "YangMills.Bridge.from_approx",
    "YangMills.Bridge.differences", "YangMills.Bridge.sign", "YangMills.Sectors.translated",
    "YangMills.Sectors.crossing", "YangMills.Sectors.corners", "YangMills.Count.dominated",
    "YangMills.Count.relative", "YangMills.Count.polarities", "YangMills.Wall.middle",
    "YangMills.Wall.discard", "YangMills.Wall.overlap", "YangMills.Wall.match_le_affinity",
    "YangMills.Filter.filtered", "YangMills.Filter.representation",
    "Challenge.resolvent_test", "Challenge.vacuum_and_mass", "Challenge.lift",
    "Challenge.through_mixture", "Challenge.both_endpoints", "Challenge.two_lengths",
    "YangMills.Transfer.threeTime_iff_gap", "YangMills.Transfer.physical_mass",
    "YangMills.Transfer.vacuum_contraction", "YangMills.Ratios.same_three",
    "YangMills.Score.dispersion", "YangMills.Variance.patch_absorb",
    "YangMills.Variance.rare_event", "YangMills.Ratios.raw_of_covariance_bound",
}
check_line = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
forbidden = re.compile(r"\b(sorry|admit|unsafe|axiom|opaque|native_decide|implemented_by|run_tac|run_cmd|axiomatically)\b")
def ensure(ok: bool, msg: str) -> None:
    if not ok: raise SystemExit(msg)

def digest(p:Path)->str: return hashlib.sha256(p.read_bytes()).hexdigest()
def output(*argv: str, cwd: Path=HOME) -> str:
    return subprocess.check_output(argv,cwd=cwd,text=True).strip()

def pinned() -> dict[str,str]:
    manifest = json.loads((HOME/'lake-manifest.json').read_text())
    entries = {}
    for rec in manifest["packages"]:
        root = HOME / ".lake" / "packages" / rec["name"]
        rev = output("git","rev-parse","HEAD",cwd=root)
        ensure(rev == rec["rev"],f"Dependency differs from pin in {root}")
        entries[rec["name"]]=rev
    ensure(entries.get('mathlib')=='c44e0c8ee63ca166450922a373c7409c5d26b00b', 'Unexpected mathlib revision')
    return entries

def validate(name: str, text: str, seen: dict[str,list[str]]) -> None:
    for line in text.splitlines():
        m = check_line.fullmatch(line)
        if not m:
            ensure(not line.strip(),f"Unexpected diagnostic in {name}: {line}")
            continue
        th, ax = m.groups()
        used = {x.strip() for x in ax.split(",") if x.strip()}
        ensure(used <= axioms, f"Unexpected dependencies of {th}: {used-axioms}")
        seen[th]=sorted(used)

def record(logs:dict[str,str],version:str,pins:dict[str,str],negative:bool):
    seen:dict[str,list[str]]={}
    sources={}
    for m in modules:
        src=HOME/(m+'.lean')
        body=src.read_text()
        ensure(not forbidden.search(body),f'Unexpected declaration or shortcut in {m}')
        validate(m,logs[m],seen)
        sources[src.name]=digest(src)
    ensure(not (required-set(seen)), f"Missing endpoints {required-set(seen)}")
    ensure(negative,"Expected rejection of the wrong three-time coefficient")
    return {"version":version,"pinned":pins,"sources":sources,
            "theorems":seen,"negative_control":"rejected","modules":modules}

def main():
    lean=shutil.which('lean')
    ensure(bool(lean),'Run under lake env. Cannot locate Lean.')
    version=output(lean,'--version')
    ensure('version 4.19.0,' in version,'Wrong Lean version')
    pins=pinned()
    prior=os.environ.get("LEAN_PATH","").split(os.pathsep)
    base=(HOME/'.lake/build').resolve()
    dep=[x for x in prior if x and not Path(x).resolve().is_relative_to(base)]
    work=HOME/'.lake'/'check'
    work.mkdir(exist_ok=True,parents=True)
    dest=Path(tempfile.mkdtemp(prefix="fresh-",dir=work))
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(dest),*dep]))
    logs={}
    for module in modules:
        print(f"Checking {module}", file=sys.stderr,flush=True)
        result=subprocess.run([lean,'-j','1','-o',str(dest/(module+'.olean')),module+'.lean'],
                              env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        logs[module]=result.stdout
        ensure(result.returncode==0, result.stdout)
        validate(module,result.stdout,{})
    print("Checking a false replacement of the first coefficient",file=sys.stderr,flush=True)
    code=(HOME/"Acceptance.lean").read_text()
    old="(r : ℂ) • gram W v s"
    ensure(code.count(old)==1, 'Mutation no longer unique')
    # Reverse the sign in the target, preserving the original proof term.
    code=code.replace(old,"(-(r : ℂ)) • gram W v s")
    bad=dest/"Rejected.lean"
    bad.write_text(code)
    neg=subprocess.run([lean,'-j','1',str(bad)],env=env,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    ensure(neg.returncode!=0 and "error:" in neg.stdout and
           ("change" in neg.stdout or "type mismatch" in neg.stdout) and
           "unknown module" not in neg.stdout.lower() and "object file" not in neg.stdout.lower(),
           "Negative control did not fail as expected.\n"+neg.stdout)
    print(json.dumps(record(logs,version,pins,True),indent=2,sort_keys=True))
    for p in dest.iterdir():
        if p.name=="Rejected.lean" or (p.stem in modules and p.suffix=='.olean'):
            try: p.unlink()
            except PermissionError: print(f'Build cache retained: {p}',file=sys.stderr)
    try: dest.rmdir()
    except OSError: pass

if __name__=='__main__': main()
