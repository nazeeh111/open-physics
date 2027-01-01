"""Verify the integer grid, derive the cut tree and emit the geometric Lean proof."""
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import matrix_table
from record_replay import require

lo,hi = 1272,1352
width = 100000000
region = (0,16000000,25000000,50000000)
ns = "CQC.Cover.Boxes.Recorded.Concrete.FirstSector"


def boxes(rows):
    result = {}
    for i in range(lo,hi):
        name,entry = rows[i][:2]
        require(name == f"rU01_{i-lo+1:04d}",i)
        left,right,bot,top = entry["box"]
        require(0 <= left < right <= region[1] and region[2] <= bot < top <= region[3],i)
        result[i]=left,right,bot,top
    return result


def grid(points):
    v=sorted(set(points))
    return [2*x for x in v]+[x+y for x,y in zip(v,v[1:])]


def audit(data):
    """Independent exact membership on every vertex, open edge and open face."""
    xs = grid(x for box in list(data.values())+[region] for x in box[:2])
    zs = grid(z for box in list(data.values())+[region] for z in box[2:])
    total=sum((r-l)*(t-b) for l,r,b,t in data.values())
    require(total==(region[1]-region[0])*(region[3]-region[2]),"sum of areas")
    for x in xs:
        for z in zs:
            require(any(2*l<=x<=2*r and 2*b<=z<=2*t for l,r,b,t in data.values()),(x,z))
    require(F(total,width**2) == F(1,25),"surface area")
    print(f"{len(data)} rows, {len(xs)*len(zs)} faces, edges and vertices. Area 1/25.")


def tree(data):
    @lru_cache(maxsize=None)
    def join(ids, box):
        if len(ids)==1:
            return "r"+str(ids[0]) if data[ids[0]] == box else None
        options=[]
        for k,method in [(0,"across"),(2,"above")]:
            for cut in sorted({data[i][k+1] for i in ids}):
                if not box[k]<cut<box[k+1]:
                    continue
                left=tuple(i for i in ids if data[i][k+1]<=cut)
                right=tuple(i for i in ids if data[i][k]>=cut)
                if len(left)+len(right)!=len(ids) or not left or not right:
                    continue
                options.append((abs(len(left)-len(right)),method,cut,left,right,k))
        for _,method,cut,l,r,k in sorted(options):
            a,b=list(box),list(box)
            a[k+1]=b[k]=cut
            left=join(l,tuple(a))
            right=join(r,tuple(b))
            if left and right:
                return method,left,right,box
        return None
    root=join(tuple(data),region)
    require(root is not None,"no cut decomposition")
    return root


def lean(data):
    def band(box):
        return "Band "+" ".join(map(str,box))
    seen=[]
    lines=[]
    def print_tree(node):
        if type(node)==str:
            seen.append(int(node[1:]))
            return node
        op,l,r,b=node
        a=print_tree(l)
        c=print_tree(r)
        name=f"join{len(lines)+1}"
        lines.append(f"  have {name} : {band(b)} := {a}.{op} {c}")
        return name
    final=print_tree(tree(data))
    require(sorted(seen)==list(range(lo,hi)) and len(lines)==hi-lo-1,"address mismatch")
    header=f"""import CQC.StripUnion

/-! The 80 consecutive addresses of U01 have a rectangular union.
All endpoints in Band are integers measured in units of 10⁻⁸.
The premise s is the exact finite verification, including both tests.
The geometry never infers a numerical test from membership or a count. -/
noncomputable section
namespace {ns}
open CQC.Cover.Physical CQC.Cover.Relative CQC.Cover.Rigidity CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 131072
set_option maxHeartbeats 250000000

theorem cover (s : Segment 1272 1352) : {band(region)} := by
"""
    atoms="".join(f"  have r{i} : {band(box)} :=\n    Band.of_row {i} (s {i} (by decide) (by decide))\n"
                  for i,box in data.items())
    return header+atoms+"\n".join(lines)+f"\n  exact {final}\n"+"""
variable {Q R : Setting} {M : Mat AB}

theorem quantitative (s : Segment 1272 1352) (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ≤ 4/25)
    (hz : largeMean Q R M ∈ Set.Icc (1/4) (1/2)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤ quantum M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  apply (cover s).classified hp hs
  · norm_num [Geometry.coord] at hx ⊢
    exact ⟨(mean_order Q R M).1,hx⟩
  norm_num [Geometry.coord] at hz ⊢
  exact hz

theorem product (s : Segment 1272 1352) (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ≤ 4/25)
    (hz : largeMean Q R M ∈ Set.Icc (1/4) (1/2)) :
    1/6400000000 * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M := by
  rw [show (1:ℝ)/6400000000 = 1/400000000 * (1/16) by norm_num]
  exact product_at hs (by norm_num) (quantitative s hp hs hx hz).1
    (Combined.weight (Bloch.mean_bound hp.1 hs) hz.1)

theorem relative (s : Segment 1272 1352) (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ≤ 4/25)
    (hz : largeMean Q R M ∈ Set.Icc (1/4) (1/2)) :
    let t := 1/400000000 * (smallMean Q R M)^2 * (1-(1/2:ℝ)^2)
    t / (1+t) * quantum M ≤ defect Q R M :=
  CQC.Cover.Relative.uniform hs (by norm_num : (0:ℝ) ≤ 1/400000000)
    (mean_order Q R M).1 (by norm_num : (1:ℝ)/2 ≤ 1)
    le_rfl hz.2 (quantitative s hp hs hx hz).1

"""+f"end {ns}\n"+"".join(f"#print axioms {ns}.{n}\n" for n in ("cover","quantitative","product","relative"))


if __name__=="__main__":
    root=Path(sys.argv[1])
    data=boxes(matrix_table.load(root/"plans",root/"CQC"))
    audit(data)
    out=Path(sys.argv[2]) if len(sys.argv)>2 else Path(__file__).resolve().parent/"CQC/FirstSector.lean"
    if len(sys.argv)>2:
        with out.open("x") as f:
            f.write(lean(data))
    else:
        require(out.read_text()==lean(data),"geometry source mismatch")
