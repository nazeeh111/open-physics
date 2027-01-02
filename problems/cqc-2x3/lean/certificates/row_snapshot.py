"""Reconstruct individual Lean proofs from their small source archive.

The ledger is evidence about compiler runs. Only the Lean proofs are
imported by the aggregate theorem. No hash is a mathematical premise.
"""
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import kernel_library
from kernel_library import check, digest
from cap_replay import validate_report

NS = "CQC.Cover.Boxes.Recorded.Concrete"
MODULE = re.compile(r"(ProofMatrix|ProofDisk|RowDone)(\d{4})(Part\d+)?")
JOB = re.compile(r"cqc-results-(\d+)-(\d+)-1")
ARCHIVE = HERE/"row-proofs.json.gz"

# Check the five permitted suffixes literally. Rebuilding a regular
# expression for each generated name costs more than reading the archive.
REPORT_SUFFIXES = frozenset([
    " does not depend on any axioms",
    " depends on axioms: [propext]",
    " depends on axioms: [propext, Classical.choice]",
    " depends on axioms: [propext, Quot.sound]",
    " depends on axioms: [propext, Classical.choice, Quot.sound]",
])


def exact_report(name, line):
    prefix = "'" + name + "'"
    return line.startswith(prefix) and line[len(prefix):] in REPORT_SUFFIXES


def inspect(archive=None):
    with gzip.open(ARCHIVE if archive is None else archive, "rt") as stream:
        data = json.load(stream)
    return inspect_data(data)


def inspect_data(data):
    workers = {}
    for c in data["caches"]:
        check(JOB.fullmatch(c["key"]) and c["job"] not in workers, c)
        workers[c["job"]] = c
    seen = {"M": set(), "D": set()}
    entries = data["proofs"]
    for name, rec in entries.items():
        m = MODULE.fullmatch(name)
        check(m and 0 <= int(m[2]) < 1753, name)
        i, body = int(m[2]), rec["source"]
        check(hashlib.sha256(body.encode()).hexdigest() == rec["sha256"], name)
        check(not re.search(r"\b(axiom|admit|sorry|sorryAx|native_decide|unsafe|"
                            r"implemented_by|ofReduceBool|ofReduceNat|extern)\b", body), name)
        expected = re.findall(r"^#print axioms (\S+)$", body, re.M)
        lines = rec["report"].splitlines()
        check(len(expected) == len(lines) > 0, name)
        for n, line in zip(expected, lines, strict=True):
            check(exact_report(n, line), n)
        for imp in re.findall(r"^import CQC\.(\w+)$", body, re.M):
            check(imp in {"RowIntervals", "RowParts", "ActiveMatrix", "SplitBlocks", "ParsedDisk", "ReadChunks",
                          "SeriesCheckpoint", "SingleTail", "ContactCheckpoint", "ProbeSplit", "MovingKeys", "TailPlan",
                          "FastTrials","GainCheckpoint","ContactPath","Visit","BlockAssembly","LaneMotion","JetTriangle","LaneCost","LaneEntry","SchurPass"} or imp in entries, imp)
        if m[3] or m[1] == "RowDone":
            continue
        side = m[1][5:]
        check(expected == [f"{NS}.Checked.{side.lower()}{i}"], name)
        target = "MatrixExecution.run" if side == "Matrix" else "RowChecks.disk directions"
        check(f"theorem {side.lower()}{i} : {target} ({i} : Address) = true :=" in body, name)
        seen[side[0]].add(i)
    earlier = set(data["earlier"])
    both = seen["M"] & seen["D"]
    check(len(earlier) == 21 and not earlier & (seen["M"] | seen["D"]), "overlap")
    check(sorted(both) == data["pairs"], "different pair list")
    for side in seen:
        check(sorted(seen[side]-both) == data["single"][side], side)
    saved = [i for i in sorted(both)
             if all(entries[f"Proof{s}{i:04d}"]["job"] in workers for s in ("Matrix", "Disk"))]
    print(f"{len(earlier)} earlier, {len(both)} new pairs, {1753-len(earlier)-len(both)} outstanding.")
    print(f"{len(saved)} pairs have two Linux modules in the recorded caches.")
    print("One-sided rows:", {k: len(v-both) for k,v in seen.items()})
    return data, saved


def joined(ids, module):
    """Each proof supplies the explicit pair at its own address."""
    check(ids and ids == sorted(set(ids)), "selection")
    imports = "".join(f"import CQC.Proof{s}{i:04d}\n" for i in ids for s in ("Matrix","Disk"))
    names = ",".join(map(str,ids))
    # The list is *written out* independently of the proof. Lean verifies
    # the same order, the two tests per index and absence of duplicates.
    proof = "\n".join(f"  apply step {i} Checked.matrix{i} Checked.disk{i}" for i in ids)
    return imports+f"""
namespace {NS}.{module}
set_option maxRecDepth 131072
set_option maxHeartbeats 300000000

def ids : List Address := [{names}]

def Good (l : List Address) := ∀ i ∈ l, row i = true

theorem step (i : Address) (m : MatrixExecution.run i = true)
    (d : RowChecks.disk directions i = true) {{tail : List Address}} (rest : Good tail) :
    Good (i :: tail) := by
  intro j hj
  rcases List.mem_cons.mp hj with e | h
  · subst j
    rw [row, RowChecks.test, Bool.and_eq_true]
    exact ⟨m, d⟩
  exact rest j h

theorem checked : Good ids := by
  unfold ids
{proof}
  intro i hi
  cases hi

theorem size : ids.length = {len(ids)} := by decide +kernel
theorem distinct : ids.Nodup := by decide +kernel

theorem remaining : passed = true ↔ ∀ i : Address, i ∉ ids → row i = true := by
  rw [all_rows]
  refine ⟨fun h i _ => h i, fun h i => ?_⟩
  by_cases hi : i ∈ ids
  · exact checked i hi
  exact h i hi

end {NS}.{module}
"""+ "".join(f"#print axioms {NS}.{module}.{n}\n" for n in ("checked","size","distinct","remaining"))


def write(p, text):
    with p.open("x") as stream:
        stream.write(text)


def readers(data,names):
    """Optional reading lemmas required by the selected numerical proofs."""
    docs=[data["proofs"][n]["source"] for n in names]
    direct={n for text in docs for n in re.findall(r"^import CQC\.(\w+)$",text,re.M)}
    if "SchurPass" in direct:
        direct.update(["BlockAssembly","SignedPairs","PairBox","PairPivots"])
    if "LaneEntry" in direct:
        direct.update(["JetTriangle","MovingKeys","LaneDigits","LaneProduct","LaneSigns","LaneSizes",
                       "LaneArithmetic","LaneJet","SparseWeight","ScaledAtom","LaneShortcut","LaneSum"])
    if "LaneCost" in direct:
        direct.update(["GainCheckpoint","ContactCheckpoint","LaneDigits","LaneProduct","LaneSigns",
                       "LaneArithmetic","LaneSizes","LaneJet"])
    if "LaneMotion" in direct:
        direct.update(["GainCheckpoint","LaneDigits","LaneProduct","LaneSigns",
                       "LaneArithmetic","LaneSizes","LaneJet"])
    if "JetTriangle" in direct:
        direct.update(["JetReflection","BlockAssembly"])
    if "BlockAssembly" in direct:
        direct.add("BlockAttachment")
    if "GainCheckpoint" in direct:
        direct.add("MovingKeys")
    if "ContactPath" in direct:
        direct.add("ProbeSplit")
    if "Visit" in direct:
        direct.add("FastTrials")
    if "FastTrials" in direct:
        direct.update(["ParsedDisk","HorizontalDyadic","HorizontalSigns","HorizontalRoll",
                       "HorizontalProbe","ProbeSplit"])
    if "ProbeSplit" in direct:
        direct.add("ContactCheckpoint")
    if "ReadChunks" in direct:
        direct.add("ParsedDisk")
    if "TailPlan" in direct:
        direct.add("SeriesCheckpoint")
    if "MovingKeys" in direct:
        direct.add("MovingCheckpoint")
    return [m for m in ("ParsedDisk","ReadChunks","SeriesCheckpoint","SingleTail","ContactCheckpoint","ProbeSplit",
                         "MovingCheckpoint","MovingKeys","GainCheckpoint","ContactPath","TailPlan","HorizontalDyadic",
                         "HorizontalSigns","HorizontalRoll","HorizontalProbe","FastTrials","Visit","BlockAttachment","BlockAssembly",
                         "LaneDigits","LaneProduct","LaneSigns","LaneSizes","LaneArithmetic","LaneJet","LaneMotion","LaneCost","JetReflection","JetTriangle",
                         "SparseWeight","ScaledAtom","LaneShortcut","LaneSum","LaneEntry",
                         "SignedPairs","PairBox","PairPivots","SchurPass")
            if m in direct]


def render(data, saved, dest):
    dest.mkdir()
    for name, entry in data["proofs"].items():
        f = dest/(name+".lean")
        write(f, entry["source"])
        validate_report(f, entry["report"])
    for n in ("RowParts", "ActiveMatrix", "SplitBlocks", *readers(data,data["proofs"])):
        write(dest/(n+".lean"), (HERE/"CQC"/(n+".lean")).read_text())
    write(dest/"CachedRows.lean", joined(saved, "CachedRows"))
    write(dest/"AllReportedRows.lean", joined(data["pairs"], "AllReportedRows"))
    print("Proof sources written. No Lean compiler was run.")


def restore(data, saved, lib, storage, out):
    """Rejoin exactly matching Linux objects from previously checked jobs."""
    cfg = json.loads((HERE/"batches/cuts.json").read_bytes())
    kernel_library.verify(lib, cfg["revision"], cfg["digest"])
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join([str(out),str(lib)]))
    package = out/"CQC"
    package.mkdir(parents=True)
    for obj in (lib/"CQC").glob("*.olean"):
        (package/obj.name).symlink_to(obj)
    loaded = set()
    for c in data["caches"]:
        d = storage/c["key"]
        manifest = d/"receipts.json"
        check(digest(manifest) == c["digest"], c["key"])
        records = json.loads(manifest.read_bytes())
        check(set(records) == {n for n,v in data["proofs"].items() if v["job"] == c["job"]}, c)
        for name, item in records.items():
            entry = data["proofs"][name]
            src, obj, log = [d/"CQC"/(name+s) for s in (".lean",".olean",".txt")]
            check(all(x.is_file() and not x.is_symlink() for x in (src,obj,log)),name)
            check(digest(src) == entry["sha256"] == item["source"],name)
            check(digest(obj) == entry["artifact"] == item["artifact"],name)
            check(log.read_text().strip() == entry["report"] == item["report"],name)
            validate_report(src, log.read_text())
            check(name not in loaded, name)
            loaded.add(name)
            (package/obj.name).symlink_to(obj)
        print("Restored",c["key"],len(records))
    check(all(f"Proof{s}{i:04d}" in loaded for i in saved for s in ("Matrix","Disk")), "input")
    if any("import CQC.SplitBlocks" in data["proofs"][n]["source"] for n in loaded):
        from kernel_batch import load_blocks
        load_blocks(out,lib)
    for helper in readers(data,loaded):
        from sector_replay import build
        build(helper,(HERE/"CQC"/(helper+".lean")).read_text(),out,lib)
    target = package/"CachedRows.lean"
    write(target, joined(saved, "CachedRows"))
    cmd = ["lean","-j1","-s131072","-DElab.async=false",
           "-DwarningAsError=true","--root="+str(out),"-o",str(target.with_suffix(".olean")),str(target)]
    run = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,text=True)
    print(run.stdout)
    from kernel_batch import normalized
    check(run.returncode == 0, "Lean aggregate")
    validate_report(target,normalized(run.stdout))
    print("Aggregate",len(saved),digest(target),digest(target.with_suffix(".olean")))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive",type=Path,help="alternative proof and receipt file")
    opt = parser.add_mutually_exclusive_group()
    opt.add_argument("--render",type=Path)
    opt.add_argument("--restore",nargs=3,type=Path,metavar=("LIBRARY","CACHES","OUTPUT"))
    args = parser.parse_args()
    data, saved = inspect(args.archive)
    if args.render:
        render(data,saved,args.render)
    if args.restore:
        restore(data,saved,*(x.resolve() for x in args.restore))
