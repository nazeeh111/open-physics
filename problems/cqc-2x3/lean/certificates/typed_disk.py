"""Emit literal disk trees from the compact certificate archive.

The Python decoder is a convenience. Lean verifies that the existing
reader gives exactly the proposed tree, flags, signs and all other fields.
"""
from pathlib import Path
import argparse
import gzip
import json
import re

HERE = Path(__file__).resolve().parent
NS = "CQC.Cover.Boxes.Recorded.Concrete"
TAGS = {"S": ".schur", "H": ".length", "R": ".right", "L": ".left", "K": ".constant"}
NODES = {"u": "line", "x": "first", "z": "second"}


def require(test, message):
    if not test:
        raise ValueError(message)


def integer(t):
    require(re.fullmatch(r"-?[0-9]+", t), "signed decimal")
    v = int(t)
    return str(v) if v >= 0 else f"({v})"


def order(t):
    require(re.fullmatch("[0-9]+", t) and int(t) <= 6000, "order")
    return str(int(t))


def rule(v):
    require(v, "missing rule")
    k, *tail = v
    if k == "F":
        require(len(tail) in (10, 11), "strip arity")
        fields = [(order if j == 4 else integer)(t) for j, t in enumerate(tail[:9])]
        strip = "⟨"+",".join(fields)+"⟩"
        m = tail[9]
        require(len(tail) == (11 if m == "S" else 10), "mode arity")
        if m == "Z":
            return "(.relative "+strip+")"
        if m == "C":
            return "(.far "+strip+" .cancel)"
        require(m in TAGS, "mode")
        value = "(.schur "+integer(tail[10])+")" if m == "S" else TAGS[m]
        return "(.far "+strip+" (.direct "+value+"))"
    if k == "M" and len(tail) == 4:
        return "(.moving %s %s %s %s)" % (integer(tail[0]), order(tail[1]), order(tail[2]), integer(tail[3]))
    if k == "G" and len(tail) == 3:
        return "(.gain %s %s %s)" % (integer(tail[0]), order(tail[1]), integer(tail[2]))
    if k == "N" and len(tail) == 2:
        return "(.near %s %s)" % (integer(tail[0]), order(tail[1]))
    require(k in ("E", "A") and not tail, "probe arity")
    return ".rim" if k == "E" else ".elementary"


def ticket(tokens):
    require(len(tokens) >= 3 and tokens[0] == "p", "record")
    n = order(tokens[1])
    require(n != "0", "positive order")
    if tokens[2] == "P":
        require(len(tokens) >= 5 and int(tokens[3]) > 0, "positive multiplier")
        probe = "(.scaled "+integer(tokens[3])+" "+rule(tokens[4:])+")"
    else:
        probe = rule(tokens[2:])
    return "⟨"+n+","+probe+"⟩"


def parse(text):
    lines = iter(text.splitlines())
    def visit(k):
        line = next(lines, None)
        require(0 < k and line, "truncated or deep tree")
        if line in NODES:
            return (NODES[line], visit(k-1), visit(k-1))
        return ticket(line.split())
    tree = visit(80)
    require(next(lines, None) is None, "trailing rows")
    return tree


def literal(t):
    if isinstance(t, str):
        return "(.leaf "+t+")"
    node, l, r = t
    return "(."+node+"\n  "+literal(l)+"\n  "+literal(r)+")"


def load(folder):
    rows = {}
    for kind in ("bounded", "tail", "free"):
        data = json.loads(gzip.decompress((folder/f"disk-{kind}.json.gz").read_bytes()))
        for name, rev, mode, text in data:
            require(type(rev) is int and rev in (0, 1), name)
            require(mode in ("tight", "plain"), mode)
            d = rows.setdefault(name, {})
            require(rev not in d, name)
            d[rev] = (mode == "tight", text)
    require(len(rows) == 1753 and sum(len(x) for x in rows.values()) == 3226, "archive size")
    values = sorted(rows.items())
    for label, ds in values:
        require(set(ds) == ({1} if label.startswith('T') else {0, 1}), label)
    return values


def pair(row):
    def one(value):
        flag, text = value
        return "("+str(flag).lower()+", some "+literal(parse(text))+")"
    front = "some "+one(row[0]) if 0 in row else "none"
    return "("+one(row[1])+",\n "+front+")"


def source(i, row):
    name = "reading"+str(i)
    return f"""import CQC.ParsedDisk

/-! The equality includes every ticket field and both flags. -/
noncomputable section
namespace {NS}.Fragments.Parsed
set_option maxRecDepth 131072
set_option maxHeartbeats 1600000000

noncomputable def value{i} : Pair :=
  {pair(row)}

theorem {name} : decode (directions {i}) = value{i} := by
  rfl

end {NS}.Fragments.Parsed
#print axioms {NS}.Fragments.Parsed.{name}
"""


def count(tree):
    return 1 if isinstance(tree, str) else count(tree[1])+count(tree[2])


def path(bits):
    return "["+",".join("true" if x == "1" else "false" for x in bits)+"]"


def chunks(row, size):
    """Each selected node is a root or a full subtree in the original order."""
    require(type(size) is int and size > 0, "positive leaf limit")
    # A missing forward direction still has a test for tail membership.
    root = ("both", parse(row[1][1]), parse(row[0][1]) if 0 in row else "tail")
    leaves, joins = [], []
    def visit(t, bits):
        if count(t) <= size:
            leaves.append(bits)
            return
        visit(t[1], bits+"0")
        visit(t[2], bits+"1")
        joins.append(bits)
    visit(root, "")
    require(len(joins)+1 == len(leaves), "binary split")
    return leaves, joins


def modules(i, row, *, size=8, group=2):
    """Use one read proof, independent arithmetic modules and one small join."""
    require(type(i) is int and 0 <= i < 1753 and type(group) is int and group > 0, "address or group")
    leaves, joins = chunks(row, size)
    yield f"Tree{i}", source(i, row)
    base = f"ProofDisk{i:04d}"
    tree = f"(tests (Index.entry ({i} : Address)) value{i})"
    def term(bits):
        return f"typed{i}at"+(bits or "Root")
    def header(imports):
        return "".join(f"import CQC.{m}\n" for m in imports)+f"""
namespace {NS}.Checked
open Fragments Fragments.Parsed
set_option maxRecDepth 131072
set_option maxHeartbeats 1600000000

"""
    def close(names):
        return "\nend "+NS+".Checked\n"+"".join("#print axioms "+NS+".Checked."+n+"\n" for n in names)
    names = []
    for offset in range(0, len(leaves), group):
        pack = leaves[offset:offset+group]
        mod = base+"Part"+str(len(names))
        names.append(mod)
        text = header([f"Tree{i}"])
        for bits in pack:
            text += (f"theorem {term(bits)} : {tree}.checked {path(bits)} := by\n"
                     "  unfold Test.checked\n  decide +kernel\n\n")
        yield mod, text.rstrip()+"\n"+close([term(b) for b in pack])
    text = header(names)
    for bits in joins:
        text += (f"private theorem {term(bits)} : {tree}.checked {path(bits)} :=\n"
                 f"  Test.join {tree} {path(bits)} {term(bits+'0')} {term(bits+'1')}\n\n")
    text += (f"theorem disk{i} : RowChecks.disk directions ({i} : Address) = true :=\n"
             f"  complete reading{i} {term('')}\n")
    yield base, text+close(["disk"+str(i)])


def stages(i, entry, rows, *, size=8, group=2):
    """Adapter for an entry of kernel_batch.archive. The original flags are checked in Lean."""
    require(type(i) is int and 0 <= i < len(rows), "address")
    name, _, back, front = entry
    key, row = rows[i]
    require(name == "r"+key and back == row[1][1] and front == (row[0][1] if 0 in row else None),
            "archive mismatch")
    yield from modules(i, row, size=size, group=group)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output", type=Path)
    ap.add_argument("indices", type=int, nargs="+")
    ap.add_argument("--folder", type=Path, default=HERE)
    ap.add_argument("--size", type=int, default=8)
    ap.add_argument("--group", type=int, default=2)
    args = ap.parse_args()
    rows = load(args.folder)
    for i in args.indices:
        require(0 <= i < len(rows), i)
        label, row = rows[i]
        for name, text in modules(i, row, size=args.size, group=args.group):
            with (args.output/(name+".lean")).open("x") as f:
                f.write(text)
            print(name)
