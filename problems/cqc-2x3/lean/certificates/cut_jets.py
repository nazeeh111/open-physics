"""Equality certificates for bounded matrices with one or more cuts.

The verifier reads the original cut plan. Locations, interval halves,
and the proposed 98 intermediate jets are all checked by Lean conversion
or explicit equalities. Guard names are taken from the structural split.
"""
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from entry_jets import NS, literal, ref, source, leaf_proof
from record_replay import require


@lru_cache(maxsize=4)
def inputs(group):
    g = ref.matrix_guides
    return ref.rows(g.COVER, group, g.data_headers(g.COVER))


def path(bits):
    return "["+",".join("true" if b == "1" else "false" for b in bits)+"]"


def leaves(tree, x, z, a="I.zeroOne", b="I.zeroOne", loc="", pattern="@"):
    if len(tree) == 2:
        yield loc,a,b,x,z,pattern.replace("@","(.leaf s)")
        return
    axis,left,right = tree
    require(axis in ("first","second"), axis)
    for bit,child in enumerate([left,right]):
        l,h = x if axis == "first" else z
        m = (l+h)//2
        pair = (m,h) if bit else (l,m)
        direction = ".lastHalf" if bit else ".firstHalf"
        pattern2 = pattern.replace("@","(."+axis+(" _ @)" if bit else " @ _)"))
        yield from leaves(child, pair if axis == "first" else x, pair if axis == "second" else z,
                          a+direction if axis == "first" else a, b+direction if axis == "second" else b,
                          loc+str(bit), pattern2)


def steps(i, entry, guards):
    label, r, _, _ = entry
    group, suffix = label[1:].split("_")
    require(group[0]=="B",label)
    data, labels = inputs(group)
    box, vertices = data[int(suffix)-1]
    require(box == r["box"],label)
    unit=(0,ref.UNIT)
    root = f"ProofMatrix{i:04d}"
    node = f"(blocks {label} (Enclose.Words.Archive.input {i}))"
    imports, proved = [], {}
    for j,(bits,a,b,x,z,pattern) in enumerate(leaves(r["tree"], unit, unit)):
        namespace = NS+f".Jet{i}Cell{j}"
        n,d,_ = ref.read("B",labels,box,vertices,x,z)[-1]
        guard = root+"Part"+str(3*j)
        require(f"matrix{i}at{bits}0 :" in guards[guard],guard)
        yield guard, guards[guard]
        prefix=root+"Part"+str(j+1)+"00"
        for name, text in leaf_proof(literal(n),literal(d),label,i,namespace,prefix,guard,
                                     a,b,pattern,path(bits),bits):
            yield name,text
        imports.append(prefix+"99")
        proved[bits]=f"Jet{i}Cell{j}.leaf0"
    require(len(proved)==r["leaves"], i)

    def join(tree, bits):
        if len(tree)==2:
            return proved[bits]
        return (f"(Test.join {node} {path(bits)} "+join(tree[1],bits+"0")+" "+
                join(tree[2],bits+"1")+")")

    body=f"""theorem matrix{i} : MatrixExecution.run ({i} : Address) = true :=
  of_blocks ({i} : Address) rfl {join(r["tree"],"")}"""
    yield root,source(imports,body,f"matrix{i}")


def existing(out):
    """The first guard of record eight was already verified separately."""
    import kernel_library
    name = "ProofMatrix0008Part0"
    obj = (out.parent/"export"/"CQC"/(name+".olean")).resolve()
    src = obj.with_suffix(".lean")
    require(kernel_library.digest(obj) == "19c4abb039d605ebdae5d9d9d06650ee3fbdaddaf5d6f02b90c37415cb1b82a1", "guard object")
    require(kernel_library.digest(src) == "b9f8831b7404ecc44530c63ee20513dd2fa96585432bdb2300dcce47c7c55f51", "guard source")
    (out/"CQC"/obj.name).symlink_to(obj)
    return {name: dict(source=src.read_text(), artifact=kernel_library.digest(obj))}
