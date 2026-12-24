"""Regenerate the complete Lean endpoint data on standard output."""
from pathlib import Path
import sys
from math import isqrt
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from grams import read_file, require
from domain import sweep


def rectangles():
    rows = []
    for f in sorted((ROOT / "tiles").glob("*.gz")):
        rows.extend(tuple(b) for b, v in read_file(f)["rectangles"])
    require(len(rows)==len(set(rows)), "duplicate rectangle")
    return rows


def plan(boxes, start=20_000_000, stop=99_950_000):
    for a,b,e,method in sweep(boxes,start,stop):
        options = sorted(q for q in boxes if q[2]<=a and b<=q[3])
        chosen = []
        last = 0
        for q in options:
            if q[0]>last:
                break
            if q[1]>last:
                chosen.append(q)
                last = q[1]
        require(last==e and chosen, "wrong endpoint")
        yield a,b,e,chosen


def hint(x,z):
    m = 10**8
    require(0 < x < z and x*x+z*z < m*m, "corner order")
    n = isqrt((x*x + z*z)*10**20)
    def k(u,d):
        return ((d+u)//(d-u)).bit_length()-1
    return (n,k(x,m),k(z,m),k(n,m*10**10))


def source(cells):
    text = [
        "import CQC.CoverCorners", "",
        "/-! Integer endpoints generated from the rectangles by coverdata.py.",
        "The kernel checks horizontal and vertical coverage and the sign of",
        "the supporting integral at each needed corner. Regional inequalities",
        "and the supporting-plane implication are explicit hypotheses. -/",
        "namespace CQC.Cover.Geometry", "open CQC.Cover.Corner", "",
        "set_option maxRecDepth 4096",
        "set_option maxHeartbeats 4000000", ""]
    def coords(tile):
        return "⟨" + ", ".join(map(str,tile)) + "⟩"
    def row(entry):
        a,b,e,tiles = entry
        lines = [", ".join(map(coords, tiles[i:i+2])) for i in range(0,len(tiles),2)]
        return f"⟨{a}, {b}, {e}, [\n    " + ",\n    ".join(lines) + "]⟩"
    groups = []
    for j in range(0,len(cells),12):
        name = f"group{j//12:02d}"
        groups.append(name)
        text.append(f"def {name} : List Slice := [")
        text.append("  " + ",\n  ".join(map(row,cells[j:j+12])) + "]\n")
    text.append("def strips : List Slice :=")
    text.append("  " + " ++\n  ".join(groups))
    text.extend(["", "theorem endpoints_checked :",
                 f"    check {cells[-1][1]} {cells[0][0]} strips = true := by",
                 "  decide +kernel", ""])
    hints = [coords(hint(e,a)) for a,b,e,tiles in cells if e<b]
    text.extend(["def shifts : List Hint := [","  "+",\n  ".join(hints)+"]","",
                 "theorem corner_signs : corners strips shifts = true := by",
                 "  decide +kernel", "",
                 "theorem right_checked : ∀ s ∈ strips, Right s :=",
                 "  corners_sound strips shifts corner_signs", ""])
    if cells[0][0]==20_000_000 and cells[-1][1]==99_950_000:
        text.extend(["theorem disk_reduction {P : ℝ → ℝ → Prop}",
            "    (input : ∀ s ∈ strips, ∀ t ∈ s.tiles, Holds P t)",
            "    (plane : ∀ x z : ℝ, 0 < x → x ≤ z → x^2+z^2 < 1 → positive x z → P x z)",
            "    (axis : ∀ z : ℝ, 0 ≤ z → z < 1 → P 0 z)",
            "    (small : ∀ x z : ℝ, 0 < x → x ≤ z → z ≤ 1/5 → P x z)",
            "    (large : ∀ x z : ℝ, 0 < x → x ≤ z → x^2+z^2 < 1 → 1999/2000 ≤ z → P x z)",
            "    {x z : ℝ} (hx : 0 ≤ x) (hz : x ≤ z) (hd : x^2+z^2 < 1) : P x z :=",
            "  all_means strips (fun s h => ⟨input s h, right_checked s h⟩)",
            "    endpoints_checked plane axis small large hx hz hd", ""])
    text.append("end CQC.Cover.Geometry")
    return "\n".join(text) + "\n"


if __name__ == "__main__":
    require(len(sys.argv)==1,"use without arguments")
    sys.stdout.write(source(list(plan(rectangles()))))
