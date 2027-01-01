"""Continue a partly proved disk by refining only its unproved subtrees."""
from pathlib import Path
import json
from hashlib import sha256
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import kernel_batch as k
from record_replay import require

RULES = json.loads((HERE/"batches/repair-inputs.json").read_bytes())
COVERED = {int(name[9:13]) for name in RULES}


def prepare(out, group):
    previous = {}
    base = out.parent/"cached"
    for n, rec in RULES.items():
        if int(n[9:13]) not in group:
            continue
        require(re.fullmatch(r"ProofDisk\d{4}Part\d+", n), n)
        require(re.fullmatch(r"cqc-results-\d+-\d+-1",rec["key"]),n)
        d = base/rec["key"]/"CQC"
        obj, src, log = (d/(n+s) for s in (".olean",".lean",".txt"))
        require(all(p.is_file() and not p.is_symlink() for p in [obj,src,log]),n)
        require(k.kernel_library.digest(obj)==rec["artifact"],n)
        require(k.kernel_library.digest(src)==rec["sha256"],n)
        k.cap_replay.validate_report(src,log.read_text())
        (out/"CQC"/obj.name).symlink_to(obj)
        previous[n] = dict(source=src.read_text(),artifact=rec["artifact"])
    return previous


def proof(i, entry, sources):
    """Existing paths must be incomparable. A new job cannot cross one."""
    name = f"ProofDisk{i:04d}"
    ns = k.iv.NS
    head = f"""import CQC.RowParts

namespace {ns}
open Fragments
set_option maxRecDepth 131072
set_option maxHeartbeats 1600000000

"""
    foot = "\nend "+ns+"\n"
    done = {}
    modules = []
    for n, text in sources.items():
        if n.startswith(name+"Part") and n in RULES:
            require(sha256(text.encode()).hexdigest()==RULES[n]["sha256"],n)
            modules.append((n,text))
            for bits in re.findall(r"^theorem disk"+str(i)+r"at([01]+) :",text,re.M):
                require(all(not b.startswith(bits) and not bits.startswith(b) for b in done),bits)
                done[bits] = n
    require(done and set(done.values()) == {n for n,_ in modules},i)
    back,front = entry[2:]
    tree = (k.read_tree(back), k.read_tree(front) if front else None)
    degree = max(int(l.split(" ",2)[1]) for l in (back+(front or "")).splitlines()
                 if l.startswith("p "))
    limit = 4 if degree <= 32 else 3 if degree <= 48 else 2
    node = f"(work ({i} : Address))"
    join = []
    used = set()
    total = 0
    new = 0

    def visit(t,b):
        nonlocal total,new
        decl = f"disk{i}at{b}"
        if b in done:
            used.add(b)
            total += k.count(t)
            return decl
        if k.count(t) <= limit and not any(prev.startswith(b) for prev in done):
            total += k.count(t)
            unit = name+"Part"+str(10000+new)
            new += 1
            body = (head+f"theorem {decl} : {node}.checked {k.path(b)} := by\n"
                    "  unfold Test.checked\n  decide +kernel\n"+foot+f"#print axioms {ns}.{decl}\n")
            modules.append((unit,body))
            return decl
        require(t is not None,"path past a leaf")
        l,r=visit(t[0],b+"0"),visit(t[1],b+"1")
        join.append(f"private theorem {decl} : {node}.checked {k.path(b)} :=\n"
                    f"  Test.join {node} {k.path(b)} {l} {r}\n\n")
        return decl

    root = visit(tree,"1")
    require(total==k.count(tree) and set(done)==used and new>0,("coverage",i))
    src = "".join("import CQC."+n+"\n" for n,_ in modules)+head+"".join(join)
    src += f"""theorem disk{i} : RowChecks.disk directions ({i} : Address) = true := by
  have h := {root}
  change (Fragments.disk (Index.entry {i}) (directions {i})).run = true at h
  rw [disk_eq] at h
  exact h
"""+foot+f"#print axioms {ns}.disk{i}\n"
    modules.append((name,src))
    return modules
