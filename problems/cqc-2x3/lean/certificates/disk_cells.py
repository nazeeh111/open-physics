"""Build complete binary subdivisions of two tile coordinates and one disk coordinate.

A compact tree has a preorder listing with inner nodes x, z, u and
leaves p followed by one ticket. Interval endpoints are inferred from
the root and the path. For the older format, every stored endpoint is
compared with its implied value before the tree is accepted.

None of this translation is part of the mathematical argument. The
emitted Lean statement must still pass its own kernel reduction.
"""
from dataclasses import dataclass
import re

UNIT = 2**43


def require(test, reason):
    if not test:
        raise ValueError(reason)


def integer(n):
    x = int(n)
    return str(x) if x >= 0 else f"({x})"


def render(values):
    require(len(values) >= 2, "missing ticket")
    n, rule, *args = values
    require(0 < int(n) <= 6000, "contact order")
    if rule == "A":
        require(not args, "elementary arguments")
        return ".elementary"
    if rule == "P":
        require(len(args) >= 2 and 0 < int(args[0]) < 2**32 and args[1] != "P", "scale")
        return ".scaled "+integer(args[0])+" ("+render([n]+args[1:])+")"
    if rule == "F":
        require(len(args) >= 10 and 0 <= int(args[4]) <= 6000, "strip")
        mode, *param = args[9:]
        strip = "⟨"+",".join(map(integer, args[:9]))+"⟩"
        if mode == "Z":
            require(not param and int(args[7]) == int(args[8]) == 0, "relative strip")
            item = ".relative "+strip
        else:
            if mode == "C":
                require(not param, "cancellation")
                test = ".cancel"
            elif mode == "S":
                require(len(param) == 1, "multiplier")
                test = "(.direct (.schur "+integer(param[0])+"))"
            else:
                require(not param, "physical bound")
                names = {"L": "left", "R": "right", "K": "constant", "H": "length"}
                require(mode in names, "unknown end rule")
                test = "(.direct ."+names[mode]+")"
            item = ".far "+strip+" "+test
    elif rule == "E":
        require(not args, "reciprocal rule")
        item = ".rim"
    else:
        require(rule in ("M", "G", "N"), "unknown rule")
        name, size = {"M": ("moving", 4), "G": ("gain", 3), "N": ("near", 2)}[rule]
        require(len(args) == size, "argument count")
        require(0 <= int(args[1]) <= 6000, "difference order")
        if rule == "M":
            require(0 <= int(args[2]) <= 6000, "moving order")
        item = "."+name+" "+" ".join(map(integer, args))
    return item


@dataclass(frozen=True)
class Node:
    kind: str
    args: tuple

    def lines(self):
        if self.kind == "p":
            yield "p "+" ".join(self.args)
        else:
            yield self.kind
            for child in self.args:
                yield from child.lines()

    def term(self):
        if self.kind == "p":
            return ".leaf ⟨"+str(int(self.args[0]))+","+render(list(self.args))+"⟩"
        label = {"x":"first","z":"second","u":"line"}[self.kind]
        return "."+label+" ("+self.args[0].term()+")\n  ("+self.args[1].term()+")"


def load(text):
    rows = [line.split() for line in text.splitlines() if line.strip()]
    root = ((0,UNIT),(0,UNIT),(-UNIT,UNIT))

    def item(args):
        render(args)
        return Node("p",tuple(args))

    def visit(i, bounds, syntax, depth):
        require(i < len(rows) and depth < 80, "truncated or excessively deep tree")
        tag,*v = rows[i]
        if syntax == "tree":
            if tag == "p":
                return item(v),i+1
            require(tag in ("x","z","u") and not v, "invalid split")
        elif syntax == "line":
            lo,hi = bounds[2]
            require(len(v) >= 3 and int(tag) == lo < int(v[0]) <= hi, "wrong line interval")
            if int(v[0]) == hi:
                return item(v[1:]),i+1
            i -= 1
            tag = "u"
        elif tag == "leaf":
            require(len(v) == 5 and tuple(map(int,v[:4])) == bounds[0]+bounds[1], "wrong tile")
            split,j = visit(i+1,bounds,"line",depth)
            require(int(v[4]) == j-i-1, "line length")
            return split,j
        else:
            require(tag in ("first","second") and not v, "invalid tile subdivision")
            tag = "x" if tag == "first" else "z"
        k = "xzu".index(tag)
        lo,hi = bounds[k]
        m = (lo+hi)//2
        require(lo < m < hi, "collapsed interval")
        a = bounds[:k]+((lo,m),)+bounds[k+1:]
        b = bounds[:k]+((m,hi),)+bounds[k+1:]
        left,j = visit(i+1,a,syntax,depth+1)
        right,j = visit(j,b,syntax,depth+1)
        return Node(tag,(left,right)),j

    require(rows, "empty proposal")
    kind = "tree" if rows[0][0] in ("x","z","u","p") else "tile"
    value,j = visit(0,root,kind,0)
    require(j == len(rows), "trailing nodes")
    return value


def module(tree, name, record, rev):
    require(re.fullmatch(r"[BTU]\d{2}_\d{4}",record), "record")
    require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*",name), "name")
    require(record[0] != "T" or rev, "tail orientation")
    term = tree.term()
    return f"""import CQC.DiskCells
import CQC.Record{record.split('_')[0]}

set_option maxHeartbeats 300000000
set_option maxRecDepth 32768
namespace CQC.Cover.Boxes.Recorded.Sweep
open CQC.Cover.Grid CQC.Cover.Vertical.Arithmetic

def {name} : Cell Ticket :=
  {term}

theorem {name}_pass :
    Cell.test r{record} {str(rev).lower()} {name} = true := by
  decide +kernel

#print axioms {name}_pass

end CQC.Cover.Boxes.Recorded.Sweep
"""


def controls():
    one = f"leaf 0 {UNIT} 0 {UNIT} 2\n{-UNIT} 0 1 N 0 1\n0 {UNIT} 1 A\n"
    two = "u\np 1 N 0 1\np 1 A\n"
    require(load(one) == load(two), "format conversion")
    mixed = "x\n"+two+"z\np 7 P 512 N 0 4\np 7 E\n"
    require("\n".join(load(mixed).lines())+"\n" == mixed, "order")
    for bad in ("", "x", two+two, two[:-2], mixed.replace("512","0"),
                mixed.replace(" N ", " P 2 N "), one+one, one.replace("leaf 0","leaf 1"),
                one.replace(" 2\n-", " 3\n-"), one.replace(f"-{UNIT} ", "-1 "), two+"r"):
        try:
            load(bad)
        except ValueError:
            continue
        raise ValueError("invalid tree accepted "+repr(bad))


if __name__ == "__main__":
    controls()
    print("Cell translation checks passed.")
