"""Verify bounded matrices using 29 upper entries and exact recovery.

This is an alternative schedule for a fresh bounded proof. It leaves every
earlier receipt intact. The shape, guard, 98 proposed jets, two final
matrix inequalities and cut tree come from the existing generators.
The universal lemmas in JetReflection and JetTriangle enforce all reflected
and zero coordinates as well as the 29 entries that require evaluation.
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from block_join import steps as full_steps
from entry_jets import NS, source
from record_replay import require
import json

# Numerical addresses are assigned only here and in the matching request.
# The public source adapter and the triangle lemmas come from the physical session.
BATCHES=("triangle","symmetric","triangleb")
SELECTED=frozenset(i for tag in BATCHES
    for i in json.loads((HERE/"batches"/(tag+".json")).read_bytes())["addresses"])


def side(base, namespace, label, d):
    """Recover the full matrix before the final join. The lower triangle
    is checked against the proposed upper triangle, even at structural zeros.
    """
    k, flag = ("D", "true") if d else ("N", "false")
    active = f"active {label} datum0 {flag}"
    claim = f"""theorem upper{k} : ∀ i j,
    Triangle.recover ({active}) witness{k} {flag} i j = witness{k} i j := by
  decide +kernel

theorem table{k} : {active} = witness{k} :=
  Triangle.restore rfl upper{k}"""
    return source([base], claim, "table"+k, namespace)


def transform(i, entry, stream):
    label, record = entry[:2]
    require(type(i) is int and 0 < i < 992 and label.startswith("rB"), "address")
    count = record["leaves"]
    require(type(count) is int and count > 0, "no leaf")
    root = f"ProofMatrix{i:04d}"
    it = iter(stream)

    def take(name):
        p, text = next(it, (None, None))
        require(p == name and type(text) is str, ("schedule", name, p))
        return text

    for j in range(count):
        namespace = NS+f".Jet{i}Cell{j}"
        prefix = f"{root}Part{j+1}00"
        guard = root+"Part"+str(3*j)
        yield guard, take(guard)
        base = prefix+"10"
        body = take(base)
        require(body.startswith("import CQC.BlockAssembly\n") and
                body.count("namespace "+namespace+"\n") == 1, base)
        require(body.count("\ndef ") == 4, "shape data")
        yield base, "import CQC.JetTriangle\n"+body.replace("\ndef ", "\nnoncomputable def ")
        for tag in ["11", "12"]:
            yield prefix+tag, take(prefix+tag)
        drop, pair = [], []
        for k, offset in [("N", 20), ("D", 30)]:
            names = []
            for u in range(7):
                part = prefix+str(offset+u)
                old = take(part)
                name = f"check{k}0row{u}"
                require(old.startswith("import CQC."+base+"\n") and
                        "theorem "+name+" : ∀ j : Fin 7," in old, part)
                names.append(name)
                if u:
                    drop.append(part)
            pair.append((" ".join(names), "table"+k))
            yield prefix+str(offset), side(base, namespace, label, k == "D")
        name = prefix+"99"
        body = take(name)
        for part in drop:
            line = "import CQC."+part+"\n"
            require(body.count(line) == 1, part)
            body = body.replace(line, "")
        for tags, name2 in pair:
            require(body.count(tags) == 1, tags)
            body = body.replace(tags, name2)
        require(body.count("Blocks.pack ") == 1 and "low0Pass high0Pass" in body and
                "checkN0row" not in body and "checkD0row" not in body, name)
        yield name, body.replace("Blocks.pack ", "Blocks.attach ")
    yield root, take(root)
    require(next(it, None) is None, "extra input")


def steps(i, entry, guards):
    yield from transform(i, entry, full_steps(i, entry, guards))
