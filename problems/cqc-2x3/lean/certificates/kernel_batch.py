"""Bounded, disjoint Lean 4 builds of concrete archive decisions.

Each compilation receives the actual data through RowIntervals. A partition
is only a scheduling device. It cannot establish a theorem, even when its
reported counts and all file hashes agree.
"""
import argparse
from threading import Lock
from concurrent.futures import ThreadPoolExecutor, as_completed
import gzip
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import cap_replay
import direction_archive
import interval_replay as iv
import kernel_library
import matrix_table
import remaining_rows
import run_table
from record_replay import require

PARTNER = frozenset(range(1292, 1297))
LOCAL = frozenset(range(1299, 1302))
FIRST = frozenset(range(1307, 1315))
RESERVED = remaining_rows.DONE | PARTNER | LOCAL | FIRST
PROOF_NS = "CQC.Cover.Boxes.Recorded.Concrete"
SIDES = ("Matrix", "Disk")
REPORT = Lock()
END = time.monotonic() + 305*60


def archive(root):
    """Use exact record names and bounds in visit order. Never infer a pass from them."""
    rows = matrix_table.load(root/"plans", root/"CQC")
    require(len(rows) == iv.WIDTH, "archive length")
    directions = {}
    for f in direction_archive.files():
        with gzip.open(f, "rt") as stream:
            data = json.load(stream)
        for label, back, _, ticket in data:
            key = ("r"+label, back)
            require(key not in directions, "duplicate disk direction")
            directions[key] = ticket
    require(len(directions) == 3226, "direction count")
    return [(name, record, directions[name, 1], directions.get((name, 0))) for name, record in rows]


def cells(s):
    return s.count("p ") if s is not None else 0


def weight(t):
    _, r, back, front = t
    # A cost estimate affects only the queue order.
    return (110 + sum(r["terms"]))*r["leaves"] + 3*(cells(back)+cells(front))


def partition(rows, chosen, bins):
    require(type(bins) is int and 1 <= bins <= len(chosen), "worker count")
    from disk_frontier import OPEN, jobs
    if set(chosen) <= OPEN:
        return jobs(rows,chosen,bins)
    require(all(type(i) is int and 0 <= i < iv.WIDTH for i in chosen), "address range")
    require(len(set(chosen)) == len(chosen) and RESERVED.isdisjoint(chosen), "overlap")
    costs = [0]*bins
    groups = [[] for _ in costs]
    for i in sorted(chosen, key=lambda n: (-weight(rows[n]), n)):
        j = min(range(bins), key=lambda k: (costs[k], k))
        groups[j].append(i)
        costs[j] += weight(rows[i])
    require(sorted(sum(groups, [])) == sorted(chosen), "lost address")
    return groups


def read_tree(text):
    lines = iter(text.splitlines())

    def read():
        line = next(lines, None)
        require(line is not None, "missing child")
        if line.startswith("p "):
            return None
        require(line in ("x", "z", "u"), "invalid cut")
        return read(), read()

    result = read()
    require(next(lines, None) is None, "trailing subtree")
    return result


def matrix_tree(t):
    if len(t) == 2:
        return None
    require(len(t) == 3 and t[0] in ("first", "second"), "invalid matrix cut")
    return matrix_tree(t[1]), matrix_tree(t[2])


def count(tree):
    return 1 if tree is None else count(tree[0])+count(tree[1])


def path(bits):
    return "["+",".join("true" if b == "1" else "false" for b in bits)+"]"


def parts(i, t, side, size):
    """Split only at existing cuts. The Lean proof rejoins the same tree."""
    label, r, back, front = t
    sparse = side == "Matrix" and label[1]=="B"
    if side == "Matrix":
        root = "0"
        tree = matrix_tree(r["tree"])
        require(count(tree) == r["leaves"], "matrix leaf count")
        active = "matrix"
        goal = f"MatrixExecution.run ({i} : Address)"
        eq = "matrix_eq"
    else:
        root = "1"
        tree = (read_tree(back), read_tree(front) if front else None)
        require(count(tree) == cells(back)+max(1, cells(front)), "disk leaf count")
        active = "disk"
        goal = f"RowChecks.disk directions ({i} : Address)"
        eq = "disk_eq"
    require(side in SIDES and size >= 1, "partition size")
    lines = ["import CQC.RowParts", "", "namespace "+iv.NS,
             "open Fragments", "set_option maxRecDepth 131072",
             "set_option maxHeartbeats 1600000000", ""]
    statement = active+str(i)
    node = "work ("+str(i)+" : Address)"
    if sparse:
        def split_guards(t):
            if t is None:
                return None, (None, None)
            return split_guards(t[0]), split_guards(t[1])

        tree = split_guards(tree)
        lines[0] = "import CQC.SplitBlocks"
        node = f"blocks {label} (Enclose.Words.Archive.input {i})"
        root = ""

    def visit(t, bits):
        name = statement+"at"+bits
        if count(t) <= size:
            proof = "by\n  unfold Test.checked\n  decide +kernel"
        else:
            left = visit(t[0], bits+"0")
            right = visit(t[1], bits+"1")
            proof = f"\n  Test.join ({node}) {path(bits)} {left} {right}"
        lines.append(f"private theorem {name} : ({node}).checked {path(bits)} :="
                     + ("" if proof.startswith("\n") else " ")+proof+"\n")
        return name

    proof = visit(tree, root)
    if sparse:
        lines += [f"theorem {statement} : {goal} = true :=",
                  f"  of_blocks ({i} : Address) rfl {proof}", "", "end "+iv.NS,
                  "#print axioms "+iv.NS+"."+statement]
        return "\n".join(lines)+"\n"
    lines += [f"theorem {statement} : {goal} = true := by", f"  have h := {proof}",
              "  change "+("((Fragments.matrix (Index.entry "+str(i)+") "
                            "(Enclose.Words.Archive.input "+str(i)+")).run = true)" if root == "0"
                           else "((Fragments.disk (Index.entry "+str(i)+") "
                           "(directions "+str(i)+")).run = true)")+" at h",
              "  rw ["+eq+"] at h", "  exact h", "", "end "+iv.NS,
              "#print axioms "+iv.NS+"."+statement]
    return "\n".join(lines)+"\n"


def decision(i, t, side, *, previous_plan=False):
    label, r, back, front = t
    if side == "Matrix" and (r["leaves"] > 1 or label[1] == "B"):
        return parts(i, t, side, 1)
    if side == "Disk":
        degree = max(int(l.split(" ", 2)[1]) for l in (back+(front or "")).splitlines()
                     if l.startswith("p "))
        # Limit the number of leaf reductions sharing a kernel invocation.
        limit = 12 if degree <= 22 else 6 if degree <= 42 else 3 if degree <= 75 else 2
        if previous_plan:
            limit = 26 if degree <= 18 else 12 if degree <= 42 else 6 if degree <= 75 else 2
        if cells(back)+cells(front) > limit:
            return parts(i, t, side, limit)
    return iv.decision(i, label, side)


def pair(i):
    m, d = (iv.named(i, side) for side in SIDES)
    return f"""import CQC.{m}
import CQC.{d}

namespace {PROOF_NS}.Kernel
theorem verified{i} : row ({i} : Address) = true := by
  rw [row, RowChecks.test, Bool.and_eq_true]
  exact ⟨Checked.matrix{i}, Checked.disk{i}⟩

end {PROOF_NS}.Kernel
#print axioms {PROOF_NS}.Kernel.verified{i}
"""


def unsplit(i, t, *, previous_plan=False):
    return [(iv.named(i, side), decision(i, t, side, previous_plan=previous_plan)) for side in SIDES] + [
        (f"RowDone{i:04d}", pair(i))]


def stages(i, entry, *, original=False, previous_plan=False, single_step=False, repair=True):
    """Free the Lean reduction cache between expensive subtrees.

    Stages 0 and 1 check the matrix and the disk. Stage 2 joins both.
    The split points come from the original Lean source. No accepted
    theorem is replaced by an axiom or a precomputed truth value.
    """
    for stage, (name, source) in enumerate(unsplit(i, entry, previous_plan=previous_plan)):
        if 992 <= i < 1272 and stage < 2 and single_step and repair:
            from tail_checkpoints import choices, generate
            if "MD"[stage] in choices(i,entry):
                for unit,text in generate(i,entry,stage):
                    yield stage,unit,text
                continue
        if stage == 1 and single_step and repair:
            from mixed_disk import MIXED, generate as mixed_proofs
            if i in MIXED:
                for unit,text in mixed_proofs(i,entry):
                    yield 1,unit,text
                continue
            from typed_frontier import ACTIVE, make as typed_make
            if i in ACTIVE:
                for unit,text in typed_make(i,entry):
                    yield 1,unit,text
                continue
            from disk_frontier import OPEN, make
            if i in OPEN:
                for unit,text in make(i,entry):
                    yield 1,unit,text
                continue
            # Preserve the original proofs for the first two B rows and
            # the nine entries around the 9/16 purity disk. Later bounded
            # rows can have many mixed probes on the same short subtree.
            if i < 992 and i not in {0,4,5,8,24,25,31,35,72,983,984,985}:
                for unit,text in make(i,entry,restored={},budget=164,prefix=30000):
                    yield 1,unit,text
                continue
            from disk_repair import COVERED, proof
            if i in COVERED:
                old = {n:s for j,n,s in stages(i,entry,previous_plan=True,repair=False) if j==1}
                for unit, text in proof(i,entry,old):
                    yield 1, unit, text
                continue
        if 0 < i < 992 and stage == 0 and not original:
            from block_join import FRESH
            from triangle_rows import SELECTED
            from packed_rows import ASSIGNED
            if i in ASSIGNED:
                from packed_rows import steps
            elif i in SELECTED:
                from triangle_rows import steps
            elif i in FRESH:
                from block_join import steps
            else:
                from cut_jets import steps
            guards = {n:t for j,n,t in stages(i,entry,original=True) if j==0}
            for unit, text in steps(i,entry,guards):
                yield 0, unit, text
            continue
        if i == 0 and stage == 0 and not original:
            from entry_jets import steps
            for _, guard, proof in guard_only(entry):
                yield 0, guard, proof
            for unit, text in steps(entry):
                yield 0, unit, text
            continue
        chunks = re.findall(r"^private theorem (\w+) : [^\n]+ := by\n"
                            r"  unfold Test.checked\n  decide \+kernel\n", source, re.M)
        if len(chunks) > 1:
            prefix = source.split("private theorem", 1)[0]
            require(prefix.startswith("import CQC.") and "namespace "+iv.NS+"\n" in prefix, name)
            imports = []
            # Each decision on a matrix cut gets an independent kernel.
            # Group at most two disk reductions in the same process.
            size = 1 if stage == 0 else 3 if previous_plan else (1 if single_step else 2)
            if len(chunks) <= size:
                yield stage, name, source
                continue
            for start in range(0, len(chunks), size):
                unit = name+"Part"+str(start//size)
                imports.append("import CQC."+unit+"\n")
                body = prefix
                checks = ""
                for declaration in chunks[start:start+size]:
                    a = source.index("private theorem "+declaration+" : ")
                    b = source.index("  decide +kernel\n", a)+len("  decide +kernel\n")
                    body += source[a+8:b]+"\n"
                    source = source[:a]+source[b+1:]
                    checks += "#print axioms "+iv.NS+"."+declaration+"\n"
                yield stage, unit, body+"end "+iv.NS+"\n"+checks
            source = "".join(imports)+source
        yield stage, name, source


def guard_only(entry):
    first = next(stages(0,entry,original=True))
    require(first[1] == 'ProofMatrix0000Part0', 'guard')
    yield first


def modules(i, entry):
    return [(n, s) for _, n, s in stages(i, entry, single_step=True)]


def limits():
    """Keep headroom on Linux hosts. A stopped process never supplies a proof."""
    path = Path("/proc/meminfo")
    if not path.is_file():
        return None
    text = path.read_text()
    return tuple(int(re.search(key+r":\s+(\d+)", text)[1])//1024
                 for key in ("MemTotal", "MemAvailable"))


def compile_module(cmd, env, out, timeout, n):
    start = time.monotonic()
    available = limits()
    while available and available[1] < 5500 and time.monotonic()-start < 45:
        time.sleep(2)
        available = limits()
    peak = 0
    with subprocess.Popen(cmd, env=env, stdout=out, stderr=subprocess.STDOUT) as child:
        while child.poll() is None:
            mem = limits()
            elapsed = time.monotonic()-start
            if mem:
                try:
                    stat = Path(f"/proc/{child.pid}/status").read_text()
                    peak = max(peak, int(re.search(r"VmHWM:\s+(\d+)", stat)[1])//1024)
                except (OSError, TypeError):
                    pass  # The compiler can exit between observations.
            if elapsed > timeout or mem and mem[1] < max(1850, mem[0]//8):
                child.terminate()
                try:
                    child.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    child.kill()
                    child.wait()
                raise RuntimeError(f"{n}: resource stop at {elapsed:.0f}s, peak {peak} MiB, host {mem}")
            try:
                child.wait(timeout=0.25 if mem and mem[1] < 5000 else 1)
            except subprocess.TimeoutExpired:
                pass
        print(f"COMPILER {n} peak {peak} MiB", flush=True)
        return child.returncode


def normalized(text):
    """Lean may wrap the two standard dependencies in a long report."""
    return re.sub(r",\n +(?=Classical\.choice,|Quot\.sound\])", ", ", text)


def ready_groups(stream, row_pairs):
    """Pair only two sibling equalities with a common, completed import."""
    active=r"ProofMatrix[0-9]{4}Part[1-9][0-9]*00[23][0-6]"
    pending=None
    for current in stream:
        stage,name,body=current
        if row_pairs and stage==0 and re.fullmatch(active,name):
            if pending is None:
                pending=current
                continue
            a=pending[2].splitlines()
            b=body.splitlines()
            deps=[x for x in a if x.startswith("import ")]
            require(len(deps)==1 and deps==[x for x in b if x.startswith("import ")]
                    and deps[0].endswith("0010") and pending[1]!=name,"parallel imports")
            yield [pending,current]
            pending=None
        else:
            if pending is not None:
                yield [pending]
                pending=None
            yield [current]
    if pending is not None:
        yield [pending]


def run_one(root, dest, i, entry, trace, timeout, subset="MD", previous=None, row_pairs=False, width=1, prepared=None, matrix_groups=False):
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join([str(dest), str(root)]))
    def prove(n, body):
        file = dest/"CQC"/(n+".lean")
        obj = file.with_suffix(".olean")
        log = file.with_suffix(".txt")
        if previous and n in previous:
            item = previous[n]
            require("Part" in n and item["source"] == body, n)
            require(obj.is_symlink() and kernel_library.digest(obj) == item["artifact"], n)
            print("REUSE", n, item["artifact"], flush=True)
            return True
        require(not any(f.exists() or f.is_symlink() for f in (file, obj, log)), n)
        with file.open("x") as stream:
            stream.write(body)
        start = time.monotonic()
        print("START", n, flush=True)
        stack = "-s786432" if n.endswith(("Part40000", "Part43001", "Part43002")) else "-s131072"
        cmd = ["lean", "-DElab.async=false", "-j1", stack, "-DwarningAsError=true",
               "--root="+str(dest), "-o", str(obj), str(file)]
        try:
            with log.open("xb") as out:
                code = compile_module(cmd, env, out, timeout, n)
            raw = log.read_text()
            content = normalized(raw)
            require(code == 0 and obj.is_file() and obj.stat().st_size > 0, (n, code))
            require(file.read_text() == body and len(content.splitlines()) == body.count('#print axioms '), n)
            cap_replay.validate_report(file, content)
            if content != raw:
                log.write_text(content)
        except (ValueError, RuntimeError, subprocess.TimeoutExpired) as e:
            print("REJECT", n, str(e)[:130], log.read_text(errors="replace")[:600], flush=True)
            return False
        item = dict(name=n, address=i, label=entry[0], source=kernel_library.digest(file),
                    artifact=kernel_library.digest(obj), report=content.strip(),
                    seconds=round(time.monotonic()-start, 2))
        line = json.dumps(item, ensure_ascii=True, sort_keys=True)
        with REPORT:
            print("ACCEPT "+line, flush=True)
            trace.write(line+"\n")
            trace.flush()
        return True

    if matrix_groups:
        import matrix_schedule
        import packed_rows
        require(subset=="M" and not previous and i in packed_rows.ASSIGNED and width==1,
                "only fresh packed matrices")
        return matrix_schedule.run(i,entry[1]["leaves"],stages(i,entry,single_step=True),
                                   prove,limits,END)
    if width!=1:
        import mixed_disk
        import disk_schedule
        require(subset=="D" and not row_pairs and not previous and i in mixed_disk.COALESCED,
                "only fresh compact disks can use parallel imports")
        # Consume exactly the modules whose dependency graph was checked.
        # Large orders can otherwise require a second full generation.
        require(prepared and prepared[-1][0]==f"ProofDisk{i:04d}","disk preflight")
        return disk_schedule.run(i,prepared,prove,width,limits,END)

    failed=set()
    for group in ready_groups(stages(i, entry, single_step=True),row_pairs):
        j=group[0][0]
        if j in failed:
            continue
        if (j < 2 and "MD"[j] not in subset) or (j == 2 and subset != "MD"):
            continue
        if time.monotonic() > END:
            print("DEFER", group[0][1], flush=True)
            return False
        if j==2 and failed:
            break
        available=limits() if len(group)>1 else None
        if len(group)==2 and available and available[1]>=12500 and (os.cpu_count() or 1)>=2:
            print("SIBLINGS",group[0][1],group[1][1],flush=True)
            with ThreadPoolExecutor(max_workers=2) as siblings:
                work=[siblings.submit(prove,n,s) for _,n,s in group]
                results=[job.result() for job in work]
        else:
            results=[prove(n,s) for _,n,s in group]
        if not all(results):
            failed.add(j)
    return not failed


def load_blocks(out, lib):
    """Check the two identities before importing their numeric consequences."""
    for name, receipt in (("ActiveMatrix", "active-axioms.txt"),
                          ("SplitBlocks", "blocks-axioms.txt")):
        local = out/"CQC"/(name+".lean")
        require(not local.exists() and not local.with_suffix(".olean").exists(), name)
        local.write_bytes((HERE/"CQC"/local.name).read_bytes())
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join([str(out), str(lib)]))
        proc = subprocess.run(["lean", "-j1", "-s131072", "-DwarningAsError=true",
                               "--root="+str(out), "-o", str(local.with_suffix(".olean")), str(local)],
                              env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(proc.stdout.decode(), flush=True)
        require(proc.returncode == 0 and proc.stdout == (HERE/receipt).read_bytes(), name)
        cap_replay.validate_report(local, proc.stdout.decode())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("request", type=Path)
    p.add_argument("library", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("index", type=int)
    args = p.parse_args()
    config = json.loads(args.request.read_bytes())
    if config.get("reuse") == "frontier":
        global END
        END = time.monotonic() + 245*60
    lib, out = args.library.resolve(), args.output.resolve()
    kernel_library.verify(lib, config["revision"], config["digest"])
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    require("version 4.19.0," in version, version)
    print(version, "host MiB", limits(), flush=True)
    out.mkdir(parents=True, exist_ok=False)
    (out/"CQC").mkdir()
    # Lean resolves a package at the first search root containing it.
    # Expose its pinned imports together with the new modules in one directory.
    for obj in (lib/"CQC").glob("*.olean"):
        (out/"CQC"/obj.name).symlink_to(obj)
    if any(i < 992 and "M" in config.get("only", {}).get(str(i), "MD")
           for i in config["addresses"]):
        load_blocks(out, lib)
        if config.get("assembly"):
            import sector_replay
            for n in ("BlockAttachment","BlockAssembly"):
                sector_replay.build(n,(HERE/"CQC"/(n+".lean")).read_text(),out,lib)
            if config.get("triangle"):
                for n in ("JetReflection","JetTriangle"):
                    sector_replay.build(n,(HERE/"CQC"/(n+".lean")).read_text(),out,lib)
    if config.get("word"):
        import packed_rows
        require(config.get("assembly") and config.get("triangle") and
                not config.get("series") and set(config["addresses"])<=packed_rows.ASSIGNED,
                "unexpected packed matrix job")
        for m in packed_rows.LANES+packed_rows.EXTRA:
            sector_replay.build(m,(HERE/"CQC"/(m+".lean")).read_text(),out,lib)
    if config.get("series"):
        from tail_checkpoints import install
        install(out,lib)
        if config.get("tail_tree"):
            import sector_replay
            sector_replay.build("TailPlan",(HERE/"CQC/TailPlan.lean").read_text(),out,lib)
    stage = out.parent/("inputs-"+str(args.index))
    stage.mkdir()
    run_table.generate(stage)
    rows = archive(stage)
    schedule = partition(rows, config["addresses"], config["bins"])
    require(0 <= args.index < len(schedule), "job number")
    group = schedule[args.index]
    require(1 <= config["parallel"] <= 3, "concurrency")
    width=config.get("width",1)
    require(type(width) is int and (width==1 or
            (width in (2,3,4) and config["parallel"]==1 and config.get("prices"))),"disk workers")
    only = config.get("only", {})
    require(all(int(i) in config["addresses"] and v in ("M", "D") for i, v in only.items()),
            "side selection")
    print("ASSIGNED", json.dumps(group), flush=True)
    prepared={}
    if config.get("visits"):
        # Check the complete source graph before starting a long mixed
        # disk calculation. This is a structural preflight only.
        from test_kernel_batch import proof_graph
        for i in group:
            all_sources=modules(i,rows[i])
            print("SOURCES",i,proof_graph(i,rows[i],all_sources),flush=True)
            if width>1:
                chosen=[s for s in all_sources if s[0].startswith(f"ProofDisk{i:04d}")]
                require(only[str(i)]=="D" and len(chosen)>0,"disk preflight")
                prepared[i]=chosen
            del all_sources
    previous = None
    if config.get("reuse") == "contact":
        from horizontal_split import resume
        import sector_replay
        sector_replay.build("ProbeSplit",(HERE/"CQC/ProbeSplit.lean").read_text(),out,lib)
        if config.get("accelerated"):
            for m in ("ParsedDisk","HorizontalDyadic","HorizontalSigns","HorizontalRoll",
                      "HorizontalProbe","FastTrials"):
                sector_replay.build(m,(HERE/"CQC"/(m+".lean")).read_text(),out,lib)
        if config.get("moving"):
            for m in ("MovingCheckpoint","MovingKeys"):
                sector_replay.build(m,(HERE/"CQC"/(m+".lean")).read_text(),out,lib)
        if config.get("gain"):
            for m in ("GainCheckpoint","ContactPath"):
                sector_replay.build(m,(HERE/"CQC"/(m+".lean")).read_text(),out,lib)
        if config.get("visits"):
            for m in ("ReadChunks","Visit"):
                sector_replay.build(m,(HERE/"CQC"/(m+".lean")).read_text(),out,lib)
        if config.get("packed"):
            from test_lanes import MODS
            if not (out/"CQC/SplitBlocks.olean").is_file():
                load_blocks(out,lib)
            for m in MODS:
                if m.startswith("Lane"):
                    sector_replay.build(m,(HERE/"CQC"/(m+".lean")).read_text(),out,lib)
        if config.get("prices"):
            sector_replay.build("LaneCost",(HERE/"CQC/LaneCost.lean").read_text(),out,lib)
        previous=resume(out,group)
    if config.get("reuse") == "typed":
        from typed_frontier import install
        previous = install(lib,out,[(i,rows[i]) for i in group])
    if config.get("reuse") == "frontier":
        from disk_frontier import link
        previous = link(out, group)
    if config.get("reuse") == "repair":
        from disk_repair import prepare
        previous = prepare(out, group)
    if 0 in group and "M" in only.get("0", "MD"):
        from entry_jets import restore_guard
        previous = restore_guard(out)
    if 8 in group and "M" in only.get("8", "MD"):
        from cut_jets import existing
        previous = {**(previous or {}), **existing(out)}
    failed = []
    with (out/"accepted.jsonl").open("x") as trace:
        with ThreadPoolExecutor(max_workers=config["parallel"]) as executor:
            work = {executor.submit(run_one, lib, out, i, rows[i], trace, 4200,
                                    only.get(str(i), "MD"), previous,
                                    config.get("assembly",False) and not config.get("triangle")
                                    and config["parallel"]==1,width,prepared.get(i),
                                    config.get("matrix_groups",False)):i for i in group}
            for f in as_completed(work):
                if not f.result():
                    failed.append(work[f])
    for obj in (lib/"CQC").glob("*.olean"):
        link = out/"CQC"/obj.name
        require(link.is_symlink() and link.resolve() == obj, link)
        link.unlink()
    print("INCOMPLETE", sorted(failed), flush=True)
    require(not failed, "at least one row is missing a proof")
    print("All", len(group), "assigned rows passed in Lean.", flush=True)


if __name__ == "__main__":
    main()
