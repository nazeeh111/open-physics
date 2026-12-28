"""Split the authenticated reverse tree for T02_0008 into thirteen proofs.

Lean checks the equality between the parsed string and the reconstructed
tree. The two joining lemmas enforce the endpoints of every child. Only the
shape of the calculation depends on the scheduling weights below.
"""
import json
import re

from record_replay import require

NAME = "T02_0008"
KEY = "direction"+NAME+"Back"
ROOT = "DiskPair"+NAME
NS = "CQC.Cover.Boxes.Recorded.Sweep"
SUB = "Sub"+NAME
TOP = "SplitT02At0008"
HEADER = """set_option maxHeartbeats 900000000
set_option maxRecDepth 65536
namespace CQC.Cover.Boxes.Recorded.Sweep
open CQC.Cover.Grid CQC.Cover.Vertical CQC.Cover.Vertical.Arithmetic
"""


def parse(body):
    """The only cuts used in this tree are first-coordinate and line cuts."""
    text = re.findall(r'  ⟨true, (".*")⟩', body)
    require(len(text) == 1 and 'def '+KEY+' : Direction' in body, 'direction')
    raw = json.loads(text[0])
    require(raw.isascii() and len(raw.splitlines()) == 51, 'tree size')
    rows = iter(raw.splitlines())

    def take():
        row = next(rows, '').split()
        require(row, 'truncated node')
        if row[0] in ('u', 'x'):
            require(len(row) == 1, 'axis')
            return row[0], take(), take()
        require(len(row) >= 3 and row[0] == 'p' and row[1].isdigit(), 'order')
        if row[2] == 'N' and len(row) == 5:
            require(all(v.isdigit() for v in row[3:]), 'near probe')
            probe = '.near '+' '.join(row[3:])
            weight = 6
        elif row[2] == 'F' and len(row) == 13 and row[-1] == 'Z':
            require(all(re.fullmatch(r'-?\d+', v) for v in row[3:-1]), 'far probe')
            probe = '.relative ⟨'+','.join(row[3:-1])+'⟩'
            weight = 1 if int(row[7]) < 50 else 4
        else:
            raise ValueError('unknown probe')
        return 'p', '(.leaf ⟨'+row[1]+','+probe+'⟩)', weight

    tree = take()
    require(next(rows, None) is None, 'trailing data')
    return text[0], tree


def weight(t):
    return t[2] if t[0] == 'p' else weight(t[1])+weight(t[2])


def lean(t):
    if t[0] == 'p':
        return t[1]
    key = 'first' if t[0] == 'x' else 'line'
    return '(.'+key+' '+lean(t[1])+'\n    '+lean(t[2])+')'


def checkpoint(body):
    literal, tree = parse(body)
    splits = []

    def walk(t, a, i):
        if weight(t) <= 8 and t[0] != 'x':
            index = str(len(splits)).zfill(2)
            splits.append((index, t, a, i))
            return 'part'+index, 'passed'+index
        require(t[0] in ('u', 'x'), 'node')
        key = 'first' if t[0] == 'x' else 'line'

        def child(pos, suffix):
            if key == 'line':
                return walk(t[pos], a, i+suffix)
            return walk(t[pos], a+suffix, i)

        left, hl = child(1, '.firstHalf')
        right, hr = child(2, '.lastHalf')
        return '(.'+key+' '+left+' '+right+')', '('+key+'Join '+hl+' '+hr+')'

    tt, proof = walk(tree, 'I.zeroOne', '(I.sym unit)')
    require(len(splits) == 13, 'subtree count')
    defs = '\n\n'.join('def part'+j+' : Cell Ticket :=\n  '+lean(t)
                       for j, t, a, i in splits)
    out = {}
    out[TOP] = f"""import CQC.RecordT02
import CQC.DiskCollection

{HEADER}
def {KEY} : Direction :=
  ⟨true, {literal}⟩

namespace {SUB}
{defs}

def full : Cell Ticket :=
  {tt}

theorem parsed : Input.read {KEY}.text = some full := by
  rfl

def segment (c : Cell Ticket) (a i : I) : Bool :=
  c.run (fun t x y => Refined.branch r{NAME} true t
    (J.xVar x) (J.yVar y) (r{NAME}.leaf x y)) a I.zeroOne i

variable {{l h : Cell Ticket}} {{a i : I}}

theorem lineJoin (hl : segment l a i.firstHalf = true)
    (hh : segment h a i.lastHalf = true) :
    segment (.line l h) a i = true := by
  rw [segment, Cell.run, Bool.and_eq_true]
  exact ⟨hl, hh⟩

theorem firstJoin (hl : segment l a.firstHalf i = true)
    (hh : segment h a.lastHalf i = true) :
    segment (.first l h) a i = true := by
  rw [segment, Cell.run, Bool.and_eq_true]
  exact ⟨hl, hh⟩

theorem recombine (h : segment full I.zeroOne (I.sym unit) = true) :
    {KEY}.run r{NAME} true = true := by
  change Refined.readTest r{NAME} true {KEY}.text = true
  unfold Refined.readTest
  rw [parsed]
  change Refined.test r{NAME} true full = true
  rw [Refined.test, Refined.equivalent]
  exact h

#print axioms parsed
#print axioms lineJoin
#print axioms firstJoin
#print axioms recombine

end {SUB}
end {NS}
"""
    for j, t, a, i in splits:
        out[TOP+'Part'+j] = f"""import CQC.{TOP}

{HEADER}
namespace {SUB}

theorem passed{j} : segment part{j} {a} {i} = true := by
  unfold segment
  rw [← Refined.equivalent _ _ _ _ _ _ 159]
  decide +kernel

#print axioms passed{j}

end {SUB}
end {NS}
"""
    imports = '\n'.join('import CQC.'+TOP+'Part'+j for j, t, a, i in splits)
    out[ROOT+'Back'] = f"""{imports}

{HEADER}
open {SUB}

theorem {KEY}_ok : {KEY}.run r{NAME} true = true :=
  recombine {proof}

#print axioms {KEY}_ok

end {NS}
"""
    return out
